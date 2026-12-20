#!/usr/bin/env python3
"""Independent from-scratch verifier for Erdős Problem #1093.

Authoritative statement (FormalConjectures/ErdosProblems/1093.lean):
  - 2 * k <= n
  - good: for every prime p, p | C(n, k) => k < p
  - deficiency(n, k) = #{0 <= i < k : n - i is k-smooth}
    where m is k-smooth iff all prime factors of m are <= k (m >= 1).

This verifier does NOT use Kummer's theorem or the m | L_k reduction.
It computes v_p(C(n, k)) directly via sum_{i=0}^{k-1} v_p(n - i) - v_p(k!),
cross-checks against math.comb(n, k) % p != 0 when n <= 10000,
and determines k-smoothness by repeated trial division by all primes <= k.
"""

from __future__ import annotations
import math
import sys


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def vp(x: int, p: int) -> int:
    assert x > 0 and p >= 2
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def vp_factorial(k: int, p: int) -> int:
    total = 0
    pw = p
    while pw <= k:
        total += k // pw
        pw *= p
    return total


def is_k_smooth(m: int, primes_le_k: list[int]) -> bool:
    if m <= 0:
        return False
    x = m
    for p in primes_le_k:
        while x % p == 0:
            x //= p
    return x == 1


def verify(n: int, k: int, cross_check_comb: bool = True) -> dict:
    """Directly verify (n, k) against the definition of Erdős Problem #1093."""
    if not isinstance(n, int) or not isinstance(k, int) or k < 1 or n < k:
        return {
            "n": n, "k": k, "valid_range": False,
            "is_good": False, "deficiency": None,
            "smooth_elements": [], "blocking_prime": None,
        }

    valid_range = (2 * k <= n)
    ps = primes_up_to(k)

    # Check goodness: for all primes p <= k, v_p(C(n, k)) == 0
    blocking_prime = None
    for p in ps:
        v_num = sum(vp(n - i, p) for i in range(k))
        v_den = vp_factorial(k, p)
        v_c = v_num - v_den
        assert v_c >= 0, f"Impossible negative valuation for ({n},{k}) at p={p}"
        if v_c > 0:
            blocking_prime = p
            break

    is_good = valid_range and (blocking_prime is None)

    # Independent cross-check via exact math.comb for small n
    if cross_check_comb and n <= 10000:
        c = math.comb(n, k)
        direct_good = valid_range and all(c % p != 0 for p in ps)
        assert direct_good == is_good, (
            f"Mismatch between valuation check ({is_good}) and math.comb ({direct_good}) for ({n},{k})"
        )

    smooth_elements = []
    for i in range(k):
        val = n - i
        if is_k_smooth(val, ps):
            smooth_elements.append(val)

    return {
        "n": n,
        "k": k,
        "valid_range": valid_range,
        "is_good": is_good,
        "deficiency": len(smooth_elements),
        "smooth_elements": sorted(smooth_elements),
        "blocking_prime": blocking_prime,
    }


def run_controls() -> bool:
    print("Running positive and negative controls on verify_1093.py...")
    ok = True

    # Positive controls (known from literature / ELS)
    positives = [
        (7, 3, 1),
        (13, 4, 1),
        (14, 4, 1),
        (23, 5, 1),
        (62, 6, 1),
        (44, 8, 2),
        (74, 10, 2),
        (174, 12, 2),
        (284, 28, 9),
        (96622, 42, 2),
    ]
    for n, k, expected_d in positives:
        r = verify(n, k)
        passed = r["is_good"] and r["deficiency"] == expected_d
        status = "PASS" if passed else "FAIL"
        print(f"  [POS {status}] ({n}, {k}): good={r['is_good']}, d={r['deficiency']} (expected {expected_d}), smooth={r['smooth_elements']}")
        if not passed:
            ok = False

    # Negative controls: range violation & non-good
    neg_cases = [
        ((7, 4), "violates 2k<=n", lambda r: not r["valid_range"] and not r["is_good"]),
        ((15, 4), "3 | C(15,4)", lambda r: r["valid_range"] and not r["is_good"] and r["blocking_prime"] == 3),
    ]
    for (n, k), label, cond in neg_cases:
        r = verify(n, k)
        passed = cond(r)
        print(f"  [NEG {'PASS' if passed else 'FAIL'}] ({n}, {k}) [{label}]: good={r['is_good']}, block_p={r['blocking_prime']}")
        if not passed:
            ok = False

    # Xu Zhang's withdrawn candidate: M = prod_{p<=k} p^{floor(log_p k)+1}, n = M + k - 1
    for k in [4, 5, 6]:
        M = 1
        for p in primes_up_to(k):
            e = int(math.floor(math.log(k) / math.log(p))) + 1
            while p ** e <= k:
                e += 1
            while p ** (e - 1) > k:
                e -= 1
            M *= p ** e
        n = M + k - 1
        r = verify(n, k)
        passed = (not r["is_good"])
        print(f"  [NEG {'PASS' if passed else 'FAIL'}] Xu Zhang k={k}, n={n}: good={r['is_good']}, block_p={r['blocking_prime']}, d={r['deficiency']}")
        if not passed:
            ok = False

    # n = M + k where M = prod_{p<=k} p^{floor(log_p k)+1}: always good with d = 0
    for k in [4, 5, 6]:
        M = 1
        for p in primes_up_to(k):
            e = 0
            while p ** e <= k:
                e += 1
            M *= p ** e
        n = M + k
        r = verify(n, k)
        passed = r["is_good"] and r["deficiency"] == 0
        print(f"  [NEG {'PASS' if passed else 'FAIL'}] M+k k={k}, n={n}: good={r['is_good']}, d={r['deficiency']}")
        if not passed:
            ok = False

    print(f"Controls overall: {'ALL PASSED' if ok else 'SOME FAILED'}")
    return ok


if __name__ == "__main__":
    if len(sys.argv) == 1 or sys.argv[1] == "--test":
        sys.exit(0 if run_controls() else 1)
    elif len(sys.argv) == 3:
        n, k = int(sys.argv[1]), int(sys.argv[2])
        print(verify(n, k))
    else:
        print("Usage: verify_1093.py [--test | <n> <k>]")
        sys.exit(2)
