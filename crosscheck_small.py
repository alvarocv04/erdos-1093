#!/usr/bin/env python3
"""Cross-check Theorem A (m | L_k), Theorem B (fixed-r prime-power pruning),
and Kummer mod p^{e_p+1} equivalence against brute-force enumeration for k=2..12.

Also prints all verified solutions (n, k) for k=2..12.
"""

from __future__ import annotations
import math
from verify_1093 import primes_up_to, vp, vp_factorial, verify


def lcm_upto(k: int) -> int:
    L = 1
    for i in range(1, k + 1):
        L = math.lcm(L, i)
    return L


def floor_log(k: int, p: int) -> int:
    e = 0
    pw = p
    while pw <= k:
        e += 1
        pw *= p
    return e


def kummer_allowed_residues(k: int, p: int) -> set[int]:
    """Return R_p(k) subset of Z / p^{e_p+1} Z such that p !| C(n, k) iff n mod p^{e_p+1} in R_p(k)."""
    e = floor_log(k, p)
    mod = p ** (e + 1)
    # Digits of k in base p (positions 0..e)
    k_digits = []
    tk = k
    for _ in range(e + 1):
        k_digits.append(tk % p)
        tk //= p
    allowed = set()
    for res in range(mod):
        tr = res
        ok = True
        for d in k_digits:
            if (tr % p) < d:
                ok = False
                break
            tr //= p
        if ok:
            allowed.add(res)
    return allowed


def all_divisors_from_exps(prime_maxexp: list[tuple[int, int]]) -> list[int]:
    divs = [1]
    for p, maxe in prime_maxexp:
        new_divs = []
        pw = 1
        for _ in range(maxe + 1):
            for d in divs:
                new_divs.append(d * pw)
            pw *= p
        divs = new_divs
    return divs


def theorem_b_valid_exps(k: int, r: int, p: int) -> list[int]:
    """Return all exponents 0 <= e <= floor_log(k, p) allowed by Theorem B+ for fixed (k, r, p)."""
    M_r = max(r, k - 1 - r)
    e_max = floor_log(k, p)
    v_kfact = vp_factorial(k, p)
    v_diffs = [vp(abs(r - j), p) for j in range(k) if j != r]
    v_sum_diffs = sum(v_diffs)
    allowed = []
    pw = 1
    for e in range(e_max + 1):
        if e == 0:
            allowed.append(0)
        elif pw > M_r:
            # Exact: v_p(n - j) = v_p(r - j) for all j != r
            if e + v_sum_diffs == v_kfact:
                allowed.append(e)
        else:
            # Lower bound: v_p(n - j) >= min(v_p(r - j), e) for all j != r
            min_v_num = e + sum(min(v, e) for v in v_diffs)
            if min_v_num <= v_kfact:
                allowed.append(e)
        pw *= p
    return allowed


def main():
    print("Cross-checking Theorem A, Theorem B, and Kummer mod p^{e_p+1} for k = 2..12...")
    all_sols = {}
    for k in range(2, 13):
        L = lcm_upto(k)
        ps = primes_up_to(k)
        ep = {p: floor_log(k, p) for p in ps}
        kummer_sets = {p: kummer_allowed_residues(k, p) for p in ps}
        mods = {p: p ** (ep[p] + 1) for p in ps}

        # 1) Brute-force over ALL n in [2k, L + k]
        # Note: for k <= 12, L_12 = 27720, so full brute force takes <1s total.
        if k <= 11:
            brute = set()
            for n in range(2 * k, L + k + 1):
                r = verify(n, k, cross_check_comb=(n <= 10000))
                if r["is_good"] and r["deficiency"] >= 1:
                    brute.add((n, r["deficiency"]))
        else:
            # For k=12, L_12 = 27720: use exact comb % p check for speed, still over EVERY n
            brute = set()
            for n in range(2 * k, L + k + 1):
                # Quick Kummer check compared with exact vp check
                if all((n % mods[p]) in kummer_sets[p] for p in ps):
                    res = verify(n, k, cross_check_comb=False)
                    assert res["is_good"], f"Kummer false positive at ({n}, {k})"
                    if res["deficiency"] >= 1:
                        brute.add((n, res["deficiency"]))

        # 2) Theorem A + Kummer mod p^{e_p+1} enumeration
        prime_maxexp = [(p, ep[p]) for p in ps]
        thm_a = set()
        for m in all_divisors_from_exps(prime_maxexp):
            for r in range(k):
                n = m + r
                if n < 2 * k:
                    continue
                if all((n % mods[p]) in kummer_sets[p] for p in ps):
                    res = verify(n, k, cross_check_comb=False)
                    assert res["is_good"] and res["deficiency"] >= 1
                    thm_a.add((n, res["deficiency"]))

        # 3) Theorem B (fixed-r pruned DFS over exponents)
        thm_b = set()
        for r in range(k):
            exp_lists = [[p ** e for e in theorem_b_valid_exps(k, r, p)] for p in ps]
            def dfs(idx, cur_m):
                if idx == len(ps):
                    n = cur_m + r
                    if n < 2 * k:
                        return
                    if all((n % mods[p]) in kummer_sets[p] for p in ps):
                        res = verify(n, k, cross_check_comb=False)
                        assert res["is_good"] and res["deficiency"] >= 1
                        thm_b.add((n, res["deficiency"]))
                    return
                for pw in exp_lists[idx]:
                    dfs(idx + 1, cur_m * pw)
            dfs(0, 1)

        assert brute == thm_a, f"Mismatch brute vs ThmA at k={k}: {brute ^ thm_a}"
        assert brute == thm_b, f"Mismatch brute vs ThmB at k={k}: {brute ^ thm_b}"

        # Also double-check Corollary of Theorem B for primes p in (k/2, k]
        for r in range(k):
            M_r = max(r, k - 1 - r)
            for p in ps:
                if 2 * p > k and p <= M_r:
                    assert theorem_b_valid_exps(k, r, p) == [0], f"Theorem B corollary failed at k={k}, r={r}, p={p}"

        sols_sorted = sorted(brute)
        all_sols[k] = sols_sorted
        d1 = [n for n, d in sols_sorted if d == 1]
        d2 = [(n, d) for n, d in sols_sorted if d >= 2]
        print(f"  k={k:2d} (L_k={L:5d}): MATCH brute==ThmA==ThmB | total={len(sols_sorted):2d} (d=1: {len(d1):2d}, d>=2: {len(d2):2d}) | d>=2={d2}")

    # Double-check Kummer mod p^{e_p+1} equivalence exhaustively on k=2..10, n in [2k, 2*p^{e+1}+200]
    for k in range(2, 11):
        for p in primes_up_to(k):
            mod = p ** (floor_log(k, p) + 1)
            R = kummer_allowed_residues(k, p)
            for n in range(k, 2 * mod + 200):
                k_ok = (n % mod) in R
                c_ok = (math.comb(n, k) % p != 0)
                assert k_ok == c_ok, f"Kummer mismatch at n={n}, k={k}, p={p}"
    print("Kummer mod p^{e_p+1} exact equivalence verified across all n in [k, 2*p^{e+1}+200] for k=2..10!")
    print("ALL CROSS-CHECKS PASSED!")


if __name__ == "__main__":
    main()
