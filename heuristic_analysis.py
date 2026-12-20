#!/usr/bin/env python3
"""Fast exact probabilistic / heuristic analysis for Erdős Problem #1093.

Computes for every k in [2, 2000]:
  - tau(L_k) = prod_{p<=k} (floor(log_p k) + 1)
  - P_kummer(k) = prod_{p<=k} |R_p(k)| / p^{e_p + 1}
  - E_naive(k) = k * tau(L_k) * P_kummer(k)
  - E_corr(k) (for k <= 250 and top spikes): per-r Theorem B+ with exact base-p
    digit correlation between v_p(m)=e and n=m+r mod p^{e_p+1}.
  - Compares against empirical counts from our exhaustive C++ runs!
"""

from __future__ import annotations
import csv
import math
import os
import sys
from collections import Counter
sys.path.append("/home/alvaro/Work/erdos-1093")
from verify_1093 import primes_up_to, vp, vp_factorial


def floor_log(k: int, p: int) -> int:
    e = 0
    pw = p
    while pw <= k:
        e += 1
        pw *= p
    return e


def kummer_digits_prob(k: int, p: int) -> tuple[int, int]:
    e = floor_log(k, p)
    tk = k
    r_sz = 1
    for _ in range(e + 1):
        d = tk % p
        r_sz *= (p - d)
        tk //= p
    return r_sz, p ** (e + 1)


def precompute_local_fracs(k: int, p: int, e_max: int) -> list[list[float]]:
    """Return frac[e][r % p^e] = fraction of units u mod p^{e_max+1-e} such that (u*p^e + r) in R_p(k)."""
    mod = p ** (e_max + 1)
    kdig = []
    tk = k
    for _ in range(e_max + 1):
        kdig.append(tk % p)
        tk //= p

    def ok_mod(nrem: int) -> bool:
        tr = nrem
        for d in kdig:
            if (tr % p) < d:
                return False
            tr //= p
        return True

    # Notice: for any fixed e, (u*p^e + r) mod p^{e_max+1} depends on:
    #   1) lower digits r mod p^e must satisfy d_j(r) >= d_j(k) for j < e
    #   2) upper digits: ((r // p^e) + u) mod p^{e_max+1-e} must be in R_upper
    # Wait: that's O(1) per (e, r mod p^e) when we count by prefix sums or just compute for e_max>=2!
    # Even simpler: the number of valid u in (Z/p^{e_max+1-e} Z)^* only depends on d_j(r) >= d_j(k) (j<e)
    # and the CARRY out of position e-1, which is just (r // p^e) mod p^{e_max+1-e}!
    # Actually we can compute exact upper counts cleanly by building ok_list of length mod//p^e!
    res = []
    pw = 1
    for e in range(e_max + 1):
        sub_mod = mod // pw
        # Compute prefix-sum style? sub_mod <= 625 for e=0 and <= 125 for e>=1 when k<=2000!
        # Wait: for e=0, sub_mod = mod, pw = 1, r % pw = 0 ALWAYS! Just 1 entry!
        if e == 0:
            # Count units u mod mod such that (u + r) in R_p(k): that depends on r mod mod!
            # Actually r only ranges in 0..k-1, so use a direct fast count for all r mod mod:
            # Even faster: for e=0, we assume u is coprime to p (NOT fixed mod mod? Wait,
            # u is ANY number coprime to p, so u + r can hit any residue EXCEPT u ≡ 0 mod p).
            # Exact count of u in [0, mod) with p !| u and (u + r) in R_p(k):
            #   = |R_p(k)| - #{t in R_p(k) : t ≡ r (mod p)}
            #   = |R_p(k)| - (|R_p(k)| / (p - k%p) if (r%p) >= k%p else 0) !
            # THAT'S EXACT AND O(1)!!
            r_sz = 1
            for d in kdig:
                r_sz *= (p - d)
            k0 = kdig[0]
            per_r0 = r_sz // (p - k0)
            tot_u = mod - mod // p
            arr = []
            for r0 in range(p):
                good = r_sz - (per_r0 if r0 >= k0 else 0)
                arr.append(good / tot_u)
            res.append(arr)  # indexed by r % p (special-cased below!)
        else:
            # For e >= 1: (u * p^e + r) mod p^{e_max+1}:
            # Bottom e digits = r mod p^e (must have each digit >= kdig[j]).
            # Upper (e_max+1-e) digits = (u + (r // p^e)) mod sub_mod, where u coprime to p!
            # By the exact same O(1) formula on the upper digits!
            r_sz_up = 1
            for d in kdig[e:]:
                r_sz_up *= (p - d)
            ke = kdig[e]
            per_re = r_sz_up // (p - ke)
            tot_u = sub_mod - sub_mod // p
            arr = []
            for r_mod in range(min(pw, k)):  # only r < k will ever be queried
                # check bottom e digits
                tr = r_mod
                ok_low = True
                for j in range(e):
                    if (tr % p) < kdig[j]:
                        ok_low = False
                        break
                    tr //= p
                if not ok_low:
                    arr.append(0.0)
                else:
                    re_dig = tr % p
                    good = r_sz_up - (per_re if re_dig >= ke else 0)
                    arr.append(good / tot_u)
            # We need (r // p^e) % p too! So index by r % (pw * p)
            arr_full = []
            pw_next = pw * p
            for r_mod in range(min(pw_next, k)):
                tr = r_mod
                ok_low = True
                for j in range(e):
                    if (tr % p) < kdig[j]:
                        ok_low = False
                        break
                    tr //= p
                if not ok_low:
                    arr_full.append(0.0)
                else:
                    re_dig = tr % p
                    good = r_sz_up - (per_re if re_dig >= ke else 0)
                    arr_full.append(good / tot_u)
            res.append(arr_full)
        pw *= p
    return res


def compute_E_corr(k: int, ps: list[int]) -> float:
    """Fast exact correlated expectation E_corr(k) using O(1) exact digit formula."""
    # Precompute prime data
    pdata = []
    for p in ps:
        e_max = floor_log(k, p)
        vk = vp_factorial(k, p)
        fracs = precompute_local_fracs(k, p, e_max)
        # Prefix sums of vp(x, p) for 1..k for fast v_sum? Direct loop is tiny for k <= 250
        pows = [p ** e for e in range(e_max + 1)]
        pdata.append((p, e_max, vk, fracs, pows))

    # Wait: precompute vp(d, p) table for d = 1..k per prime
    e_corr_sum = 0.0
    for r in range(k):
        Mr = max(r, k - 1 - r)
        log_prod = 0.0
        zero = False
        for p, e_max, vk, fracs, pows in pdata:
            if 2 * p > k:
                # e_max = 1
                loc = fracs[0][r % p]
                if p > Mr:
                    loc += fracs[1][r]  # since r < k < p*p
            else:
                # Compute allowed e by ELS93 Lemma 2 + Theorem B+
                v_els = vk - vp_factorial(r, p) - vp_factorial(k - 1 - r, p)
                vdiffs = []
                # only j != r with p | (r - j) have nonzero vp!
                j_hi = (k - 1 - r) // p
                j_lo = r // p
                for m in range(1, j_hi + 1):
                    vdiffs.append(vp(m * p, p))
                for m in range(1, j_lo + 1):
                    vdiffs.append(vp(m * p, p))
                loc = fracs[0][r % p]
                for e in range(1, min(e_max, v_els) + 1):
                    pw = pows[e]
                    if pw > Mr:
                        ok = (e == v_els)
                    else:
                        ok = (e + sum(v if v < e else e for v in vdiffs) <= vk)
                    if ok:
                        loc += fracs[e][r % (pw * p)]
            if loc <= 0.0:
                zero = True
                break
            log_prod += math.log(loc)
        if not zero:
            e_corr_sum += math.exp(log_prod)
    return e_corr_sum


def analyze(k_max: int = 2000, csv_paths: list[str] | None = None):
    emp_counts = Counter()
    if csv_paths:
        for cp in csv_paths:
            if os.path.exists(cp):
                with open(cp) as f:
                    for row in csv.DictReader(f):
                        emp_counts[int(row["k"])] += 1

    rows = []
    for k in range(2, k_max + 1):
        ps = primes_up_to(k)
        log_tau = 0.0
        log_pkum = 0.0
        for p in ps:
            e = floor_log(k, p)
            log_tau += math.log10(e + 1)
            rsz, mod = kummer_digits_prob(k, p)
            log_pkum += math.log10(rsz) - math.log10(mod)
        log_E_naive = math.log10(k) + log_tau + log_pkum

        log_E_corr = float("nan")
        if k <= 260 or (k <= 1000 and log_E_naive > -0.8) or (k > 1000 and log_E_naive > -1.0):
            ec = compute_E_corr(k, ps)
            log_E_corr = math.log10(ec) if ec > 0 else -999.0

        rows.append((k, log_tau, log_pkum, log_E_naive, log_E_corr, emp_counts[k]))

    with open("/home/alvaro/Work/erdos-1093/heuristic_table.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["k", "log10_tau", "log10_Pkum", "log10_E_naive", "log10_E_corr", "empirical"])
        for row in rows:
            w.writerow([row[0], f"{row[1]:.4f}", f"{row[2]:.4f}", f"{row[3]:.4f}",
                        f"{row[4]:.4f}" if not math.isnan(row[4]) else "", row[5]])

    print("=== Empirical vs Heuristic (buckets) ===")
    for lo, hi in [(2, 20), (21, 42), (43, 60), (61, 85), (86, 120), (121, 160), (161, 180), (181, 200)]:
        emp = sum(r[5] for r in rows if lo <= r[0] <= hi)
        en = sum(10 ** r[3] for r in rows if lo <= r[0] <= hi)
        ec = sum(10 ** r[4] for r in rows if lo <= r[0] <= hi and r[4] > -100)
        print(f"  k={lo:3d}..{hi:3d}: empirical={emp:4d} | E_naive={en:9.2f} | E_corr={ec:9.2f} | emp/E_corr={emp/ec if ec else 0:.3f}")

    print("\n=== Top 30 highest E_naive(k) spikes for k in (160, 2000] ===")
    spikes = sorted([r for r in rows if r[0] > 160], key=lambda x: -x[3])[:30]
    for k, lt, lp, len_, lec, emp in spikes:
        ec_str = f"{10**lec:.3e}" if (not math.isnan(lec) and lec > -100) else ("0" if not math.isnan(lec) else "n/a")
        print(f"  k={k:4d}: E_naive={10**len_:.3e} | E_corr={ec_str:>9s} | log10_tau={lt:6.2f} | log10_Pkum={lp:7.2f}")

    print("\n=== Median & Max E_naive(k) by range ===")
    for lo, hi in [(101, 200), (201, 500), (501, 1000), (1001, 2000)]:
        sub = [r for r in rows if lo <= r[0] <= hi]
        best = max(sub, key=lambda x: x[3])
        med = sorted(r[3] for r in sub)[len(sub)//2]
        print(f"  k={lo:4d}..{hi:4d}: median E_naive={10**med:.3e} | max E_naive={10**best[3]:.3e} at k={best[0]}")

    # Sanity check: print our hit k values!
    print("\n=== E_corr at discovered large k (k >= 95) ===")
    for k, lt, lp, len_, lec, emp in rows:
        if k >= 95 and emp > 0:
            print(f"  k={k:3d}: emp={emp} | E_naive={10**len_:.3e} | E_corr={10**lec:.3e}")


if __name__ == "__main__":
    csvs = [
        "/home/alvaro/Work/erdos-1093/results_exhaustive_k2_200.csv",
    ]
    analyze(2000, csvs)
