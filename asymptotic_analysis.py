#!/usr/bin/env python3
"""Exact asymptotic verification, crossover analysis, offset profile C(alpha),
and structural factorization summary for Erdős Problem #1093.
"""

from __future__ import annotations
import csv
import math
import os
import sys
from scipy import integrate
sys.path.append("/home/alvaro/Work/erdos-1093")
from verify_1093 import primes_up_to, vp, vp_factorial
from heuristic_analysis import floor_log, precompute_local_fracs


def exact_local_factor_at_rp(k: int, r: int, p: int, e_max: int, fracs: list[list[float]]) -> float:
    Mr = max(r, k - 1 - r)
    if 2 * p > k:
        return fracs[0][r % p] + (fracs[1][r] if p > Mr else 0.0)
    vk = vp_factorial(k, p)
    j_hi = (k - 1 - r) // p
    j_lo = r // p
    vdiffs = [vp(x * p, p) for x in range(1, j_hi + 1)] + [vp(x * p, p) for x in range(1, j_lo + 1)]
    vsum = sum(vdiffs)
    loc = fracs[0][r % p]
    pw = 1
    for e in range(1, e_max + 1):
        pw *= p
        ok = (e + vsum == vk) if pw > Mr else (e + sum(v if v < e else e for v in vdiffs) <= vk)
        if ok:
            loc += fracs[e][r % (pw * p)]
    return loc


def compute_C_alpha(alpha: float, M_MAX: int = 200) -> float:
    """Compute asymptotic constant C(alpha) for r = floor(alpha * k), assuming 0 < alpha <= 0.5.
    For p in (k/(m+1), k/m], write k = m*p + a (0 <= a < p), u = a/p in [0, 1).
    Notice r/p = alpha * (m + u).
    When is e = 1 allowed by Theorem B+?
      #{j != r : p | r-j} = floor(r/p) + floor((k-1-r)/p)
        = floor(alpha*(m+u)) + floor((1-alpha)*(m+u)).
      Since alpha*(m+u) + (1-alpha)*(m+u) = m + u, the sum of floors is:
        m      if frac(alpha*(m+u)) + frac((1-alpha)*(m+u)) = u  (wait: always m or m-1!)
        m - 1  otherwise!
      Specifically, e = 1 is allowed (1 + sum <= m) iff sum == m - 1, i.e.,
        frac(alpha*(m+u)) >= u  (equivalently, r mod p >= k mod p!!).
      Let's double check that!
        Let r = q1*p + r0, k - r = q2*p + s0 (0 <= r0, s0 < p).
        Since k = (q1 + q2)*p + (r0 + s0):
          - If r0 + s0 < p: k mod p = r0 + s0 >= r0 (strictly if s0 > 0), AND q1 + q2 = m!
            Wait: floor((k-1-r)/p) = q2 if s0 >= 1 else q2 - 1.
            So sum = q1 + q2 = m (FORBIDDEN!) when s0 >= 1!
          - If r0 + s0 >= p: k mod p = r0 + s0 - p < r0 (since s0 < p), AND q1 + q2 = m - 1!
            So sum = q1 + q2 = m - 1 (ALLOWED!), AND r0 >= k mod p (AUTOMATICALLY holds!).
      WHOA, WHAT A CLEAN EXACT IFF!!
      For ANY 0 < alpha <= 0.5 and p in (k/(m+1), k/m] with x = p/k, u = 1/x - m in [0, 1):
        - Condition (e=1 allowed AND r0 >= k mod p)  <==>  frac(alpha/x) > 1/x - m = u!
        - When true: local factor -> 1 + (m + 1 - 1/x) = m + 2 - 1/x!
        - When false: local factor -> m + 1 - 1/x!
    """
    # Verify identity at alpha=0.5: frac(0.5*(m+u)) = u/2 < u for even m; 0.5 + u/2 > u for odd m! EXACT MATCH!
    total = 0.0
    for m in range(1, M_MAX + 1):
        lo, hi = 1.0 / (m + 1), 1.0 / m
        # Integrate in u = 1/x - m in [0, 1], dx = du / (m + u)^2
        def integrand(u: float) -> float:
            z = m + u
            frac_az = (alpha * z) - math.floor(alpha * z)
            if frac_az > u:
                val = 2.0 - u  # 1 + (1 - u)
            else:
                val = 1.0 - u
            if val <= 0.0:
                return 0.0
            return math.log(val) / (z * z)
        # Split integral at points where alpha*(m+u) is an integer or frac_az == u
        # Using fine subintervals / quad with break points for high precision
        breaks = [0.0, 1.0]
        j_lo = math.floor(alpha * m)
        j_hi = math.ceil(alpha * (m + 1))
        for j in range(j_lo, j_hi + 1):
            # alpha*(m+u) = j  =>  u = j/alpha - m
            u1 = j / alpha - m
            if 0.0 < u1 < 1.0:
                breaks.append(u1)
            # alpha*(m+u) - j = u  =>  u*(1 - alpha) = alpha*m - j  =>  u = (alpha*m - j)/(1 - alpha)
            u2 = (alpha * m - j) / (1.0 - alpha)
            if 0.0 < u2 < 1.0:
                breaks.append(u2)
        breaks = sorted(set(breaks))
        for a, b in zip(breaks, breaks[1:]):
            if b - a > 1e-14:
                val, _ = integrate.quad(integrand, a, b, epsabs=1e-12, limit=100)
                total += val
    # Tail estimate:
    # - For alpha = 0.5, odd m has frac(0.5*(m+u)) > u for all u in [0,1) and even m for none,
    #   giving 0.5 * int_0^1 [log(2-u) + log(1-u)] du = log(2) - 1 ≈ -0.306853.
    # - For general alpha with equidistributed frac(alpha*m), P(frac(theta + alpha*u) > u) = 1 - u,
    #   giving int_0^1 [(1-u)*log(2-u) + u*log(1-u)] du = 1/4 - 3/4 = -0.5 exact!
    if abs(alpha - 0.5) < 1e-12:
        tail_avg = (math.log(2.0) - 1.0) / (M_MAX + 1)
    else:
        tail_avg = -0.5 / (M_MAX + 1)
    return total + tail_avg


def exact_C_mid_check():
    print("=== 1. Exact C_mid (alpha = 0.5), C_2 (second-order term), and C_naive ===")
    c_odd = 0.0
    c_even = 0.0
    c2 = 0.0
    c_naive_sum = 0.0
    M_MAX = 1000
    for m in range(1, M_MAX + 1):
        lo, hi = 1.0 / (m + 1), 1.0 / m
        if m % 2 == 1:
            v, _ = integrate.quad(lambda x: math.log(m + 2.0 - 1.0 / x), lo, hi, epsabs=1e-13)
            c_odd += v
            v2, _ = integrate.quad(lambda x: math.log(m + 2.0 - 1.0 / x) * math.log(1.0 / x), lo, hi, epsabs=1e-13)
            c2 += v2
        else:
            v, _ = integrate.quad(lambda x: math.log(m + 1.0 - 1.0 / x), lo, hi, epsabs=1e-13)
            c_even += v
            v2, _ = integrate.quad(lambda x: math.log(m + 1.0 - 1.0 / x) * math.log(1.0 / x), lo, hi, epsabs=1e-13)
            c2 += v2
        vn, _ = integrate.quad(lambda x: math.log(m + 1.0 - 1.0 / x), lo, hi, epsabs=1e-13)
        c_naive_sum += vn
    tail = (math.log(2.0) - 1.0) / (M_MAX + 1)
    c_mid = c_odd + c_even + tail
    c_naive = math.log(2.0) + c_naive_sum + (-1.0 / (M_MAX + 1))
    print(f"  m=1..{M_MAX}: odd={c_odd:+.8f}, even={c_even:+.8f}, tail={tail:+.8f}, TOTAL C_mid = {c_mid:+.8f}")
    print(f"  C_naive (uncorrelated, m=1..{M_MAX} + tail) = {c_naive:+.8f}")
    print(f"  C_2 (second-order k/(log k)^2 coefficient, m=1..{M_MAX}) = {c2:+.8f}")
    return c_mid


def pnt_debiased_check(c_mid: float):
    print("\n=== 2. PNT-debiased convergence of (1/k) * sum_{sqrt(k)<p<=k} log(loc_p / (1 - m/p)) * log(p) -> C_mid ===")
    for k in [10000, 50000, 150000, 500000]:
        ps = primes_up_to(k)
        r = k // 2
        s = 0.0
        for p in ps:
            if p * p <= k:
                continue
            m = k // p
            a = k - m * p
            r1 = r // p
            r0 = r - r1 * p
            rsz = (p - m) * (p - a)
            c0 = rsz - ((p - m) if r0 >= a else 0)
            f0 = c0 / (p * (p - 1))
            cnt = (r // p) + ((k - 1 - r) // p)
            f1 = (p - m) / (p - 1) if (1 + cnt <= m and r0 >= a) else 0.0
            loc = f0 + f1
            s += math.log(loc / ((p - m) / p)) * math.log(p)
        val = s / k
        print(f"  k={k:6d}: debiased={val:+.6f} (diff from C_mid = {val - c_mid:+.6f})")


def exact_crossover():
    print("\n=== 3. Exact E_mid(k) across the false desert and crossover (r = floor(k/2)) ===")
    # Note: for k up to 300000, small primes satisfy p <= sqrt(k) <= 548.
    # For each small prime, exact_local_factor_at_rp is fast if we avoid recomputing big precompute_local_fracs
    # when e=0..e_max is checked directly!
    for k in [10000, 50000, 100000, 150000, 200000, 300000, 400000, 600000]:
        ps = primes_up_to(k)
        r = k // 2
        Mr = max(r, k - 1 - r)
        s_small = 0.0
        s_big = 0.0
        zero = False
        for p in ps:
            if p * p > k:
                m = k // p
                a = k - m * p
                r1 = r // p
                r0 = r - r1 * p
                rsz = (p - m) * (p - a)
                c0 = rsz - ((p - m) if r0 >= a else 0)
                f0 = c0 / (p * (p - 1))
                cnt = (r // p) + ((k - 1 - r) // p)
                f1 = (p - m) / (p - 1) if (1 + cnt <= m and r0 >= a) else 0.0
                loc = f0 + f1
                s_big += math.log(loc)
            else:
                e_max = floor_log(k, p)
                kdig = []
                tk = k
                for _ in range(e_max + 1):
                    kdig.append(tk % p); tk //= p
                # e = 0 exact
                rsz = 1
                for d in kdig: rsz *= (p - d)
                per_r0 = rsz // (p - kdig[0])
                c0 = rsz - (per_r0 if (r % p) >= kdig[0] else 0)
                mod = p ** (e_max + 1)
                loc = c0 / (mod - mod // p)
                # e >= 1 exact using O(1) digit formula per e
                vk = vp_factorial(k, p)
                v_els = vk - vp_factorial(r, p) - vp_factorial(k - 1 - r, p)
                j_hi = (k - 1 - r) // p
                j_lo = r // p
                vdiffs = [vp(x * p, p) for x in range(1, j_hi + 1)] + [vp(x * p, p) for x in range(1, j_lo + 1)]
                pw = 1
                for e in range(1, min(e_max, v_els) + 1):
                    pw *= p
                    ok = (e == v_els) if pw > Mr else (e + sum(v if v < e else e for v in vdiffs) <= vk)
                    if ok:
                        tr = r
                        ok_low = True
                        for j in range(e):
                            if (tr % p) < kdig[j]:
                                ok_low = False; break
                            tr //= p
                        if ok_low:
                            r_sz_up = 1
                            for d in kdig[e:]: r_sz_up *= (p - d)
                            ke = kdig[e]
                            per_re = r_sz_up // (p - ke)
                            sub_mod = mod // pw
                            tot_u = sub_mod - sub_mod // p
                            good_u = r_sz_up - (per_re if (tr % p) >= ke else 0)
                            loc += good_u / tot_u
                if loc <= 0.0:
                    zero = True; break
                s_small += math.log(loc)
        if zero:
            print(f"  k={k:6d}: E_mid = 0")
        else:
            tot = s_small + s_big
            print(f"  k={k:6d}: small={s_small:+8.2f} | big={s_big:+9.2f} | log E_mid={tot:+9.2f} (log10={tot/math.log(10):+7.2f}) | scaled={tot*math.log(k)/k:+.5f}")


def offset_profile():
    print("\n=== 4. Offset profile C(alpha) for alpha in (0, 0.5] (fixed tail -0.5/(M+1) for alpha!=0.5) ===")
    for alpha in [0.1, 0.25, 1.0 / 3.0, 0.4, 0.45, 0.48, 0.49, 0.495, 0.498, 0.499, 0.5]:
        ca = compute_C_alpha(alpha, M_MAX=400)
        print(f"  alpha={alpha:.4f}: C(alpha) = {ca:+.8f}")


def factorize_small_primes(m: int, k: int) -> list[tuple[int, int]]:
    ps = primes_up_to(k)
    fac = []
    x = m
    for p in ps:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            fac.append((p, e))
    assert x == 1, f"Not {k}-smooth! remainder={x}"
    return fac


def structural_summary():
    print("\n=== 5. Structural summary of all discovered solutions with k >= 95 ===")
    csvs = [
        "/home/alvaro/Work/erdos-1093/res_86_150.csv",
        "/home/alvaro/Work/erdos-1093/res_151_175.csv",
        "/home/alvaro/Work/erdos-1093/res_176_180.csv",
        "/home/alvaro/Work/erdos-1093/spike_190.csv",
        "/home/alvaro/Work/erdos-1093/spike_192.csv",
        "/home/alvaro/Work/erdos-1093/spike_196.csv",
    ]
    rows = []
    seen = set()
    for cp in csvs:
        if not os.path.exists(cp):
            continue
        with open(cp) as f:
            for row in csv.DictReader(f):
                k = int(row["k"])
                n = int(row["n"])
                d = int(row["d"])
                if k < 95 or (k, n) in seen:
                    continue
                seen.add((k, n))
                rows.append((k, n, d))
    rows.sort()
    for k, n, d in rows:
        ps = primes_up_to(k)
        smooth = []
        for r in range(k):
            val = n - r
            x = val
            for p in ps:
                while x % p == 0:
                    x //= p
            if x == 1:
                smooth.append((r, val))
        assert len(smooth) == d
        for r, m in smooth:
            # Factor L_k / m
            missing = []
            for p in ps:
                em = floor_log(k, p)
                vm = vp(m, p)
                if vm < em:
                    missing.append(f"{p}^{em-vm}" if em - vm > 1 else f"{p}")
            n_big_primes_in_m = sum(1 for p in ps if 2 * p > k and m % p == 0)
            n_big_primes_tot = sum(1 for p in ps if 2 * p > k)
            print(f"  k={k:3d} d={d} r={r:2d} (r/k={r/k:.3f}) n_digits={len(str(n))} | p>k/2 in m: {n_big_primes_in_m}/{n_big_primes_tot} | L_k/m ({len(missing)} primes) = {'*'.join(missing[:10])}{'...' if len(missing)>10 else ''}")


if __name__ == "__main__":
    cm = exact_C_mid_check()
    pnt_debiased_check(cm)
    exact_crossover()
    offset_profile()
    structural_summary()
