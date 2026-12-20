#!/usr/bin/env python3
"""Empirical Monte Carlo audit of the prime-independence assumption behind C_mid ≈ +0.04367.

For k in {50, 100, 150, 300, 1000} at r = floor(k/2):
  Draws N_SAMPLES random integers m | L_k by sampling each prime exponent e_p
  independently uniformly from the Theorem B+ allowed exponents for (k, r, p).
  Then measures:
    1) Marginal pass rate P_emp(E_p) vs theoretical loc_p / |allowed_p| (max diff & rel diff).
    2) Max pairwise Pearson correlation |Corr(E_p, E_q)| across ALL pairs p < q <= k
       (compared against expected MC noise floor ~ 3 / sqrt(N_SAMPLES)).
    3) Joint pass rate over the first s primes (ordered by smallest pass rate) vs
       the independence prediction prod_{i<=s} P_theory(E_{p_i})!
"""

from __future__ import annotations
import math
import sys
import numpy as np
sys.path.append("/home/alvaro/Work/erdos-1093")
from verify_1093 import primes_up_to, vp, vp_factorial
from heuristic_analysis import floor_log, precompute_local_fracs


def allowed_exps_for_krp(k: int, r: int, p: int, e_max: int) -> list[int]:
    Mr = max(r, k - 1 - r)
    if 2 * p > k:
        return [0, 1] if p > Mr else [0]
    vk = vp_factorial(k, p)
    j_hi = (k - 1 - r) // p
    j_lo = r // p
    vdiffs = [vp(x * p, p) for x in range(1, j_hi + 1)] + [vp(x * p, p) for x in range(1, j_lo + 1)]
    vsum = sum(vdiffs)
    out = [0]
    pw = 1
    for e in range(1, e_max + 1):
        pw *= p
        ok = (e + vsum == vk) if pw > Mr else (e + sum(v if v < e else e for v in vdiffs) <= vk)
        if ok:
            out.append(e)
    return out


def main():
    rng = np.random.default_rng(10932026)
    N_SAMPLES = 200_000
    noise_3sig = 3.0 / math.sqrt(N_SAMPLES)
    print(f"Monte Carlo prime-independence audit (N_SAMPLES={N_SAMPLES:,}, 3-sigma corr noise={noise_3sig:.4f})\n")

    for k in [50, 100, 150, 300, 1000]:
        r = k // 2
        ps = primes_up_to(k)
        P = len(ps)

        # Build prime metadata & exact theoretical pass probability per prime
        e_max_list = []
        mods = []
        kdigs = []
        allowed_lists = []
        p_theory = []

        for p in ps:
            em = floor_log(k, p)
            e_max_list.append(em)
            mods.append(p ** (em + 1))
            kd = []
            tk = k
            for _ in range(em + 1):
                kd.append(tk % p)
                tk //= p
            kdigs.append(kd)
            al = allowed_exps_for_krp(k, r, p, em)
            allowed_lists.append(al)

            # Exact theoretical P(E_p | e_p ~ Unif(al))
            fracs = precompute_local_fracs(k, p, em)
            loc = 0.0
            for e in al:
                if e == 0:
                    loc += fracs[0][r % p]
                else:
                    pw = p ** e
                    loc += fracs[e][r % (pw * p)]
            p_theory.append(loc / len(al))

        # Precompute residue of every prime power p_i^{e_i} modulo every prime's mod_j!
        # Vectorized sampling: for each prime i, sample exponent index array of size N_SAMPLES
        exp_indices = [rng.integers(0, len(allowed_lists[i]), size=N_SAMPLES) for i in range(P)]

        # Precompute allowed boolean lookup table for every prime p_j (only size mod_j)
        # Note: for k=1000, largest mod_j is 997^2 = 994,009 (fast in numpy!)
        # Actually checking Kummer digits on the fly for n_rem in [0, mod_j) is super fast in numpy!
        def kummer_ok_vec(arr: np.ndarray, p: int, kd: list[int]) -> np.ndarray:
            ok = np.ones(arr.shape[0], dtype=bool)
            t = arr.copy()
            for d in kd:
                if d > 0:
                    ok &= ((t % p) >= d)
                t //= p
            return ok

        # Compute E[s, j] = pass indicator for sample s at prime p_j
        # For k=1000 (168 primes), full matrix is 168 * 200k = 33.6 MB!
        E = np.empty((P, N_SAMPLES), dtype=np.bool_)
        for j in range(P):
            mod_j = mods[j]
            p_j = ps[j]
            m_mod = np.ones(N_SAMPLES, dtype=np.int64)
            for i in range(P):
                al = allowed_lists[i]
                if len(al) == 1 and al[0] == 0:
                    continue
                vals = np.array([pow(ps[i], e, mod_j) for e in al], dtype=np.int64)
                m_mod = (m_mod * vals[exp_indices[i]]) % mod_j
            n_mod = (m_mod + r) % mod_j
            E[j] = kummer_ok_vec(n_mod, p_j, kdigs[j])

        # 1) Marginal check
        p_emp = E.mean(axis=1)
        p_th = np.array(p_theory)
        diffs = p_emp - p_th
        z_scores = np.abs(diffs) / np.sqrt(np.maximum(p_th * (1.0 - p_th), 1e-12) / N_SAMPLES)
        max_abs_diff = float(np.max(np.abs(diffs)))
        max_z = float(np.max(z_scores))
        worst_idx = int(np.argmax(z_scores))

        # 2) Pairwise Pearson correlation across all distinct pairs (i < j)
        # Standardize active rows (skip constant 0 or 1 rows)
        stds = E.std(axis=1)
        active = stds > 0
        E_act = E[active].astype(np.float64)
        E_act -= E_act.mean(axis=1, keepdims=True)
        E_act /= stds[active, None]
        corr = (E_act @ E_act.T) / N_SAMPLES
        np.fill_diagonal(corr, 0.0)
        max_corr = float(np.max(np.abs(corr)))
        # Find worst pair
        act_ps = [ps[i] for i in range(P) if active[i]]
        wi, wj = np.unravel_index(int(np.argmax(np.abs(corr))), corr.shape)
        # Also count pairs exceeding 4*sigma
        n_pairs = corr.shape[0] * (corr.shape[0] - 1) // 2
        n_exc_4s = int(np.sum(np.abs(np.triu(corr, k=1)) > 4.0 / math.sqrt(N_SAMPLES)))

        # 3) Joint pass rate on the tightest s primes (with expected count >= 20 for stability)
        order = np.argsort(p_th)
        joint_mask = np.ones(N_SAMPLES, dtype=bool)
        joint_th = 1.0
        joint_report = []
        for step, idx in enumerate(order, 1):
            next_th = joint_th * p_th[idx]
            if next_th * N_SAMPLES < 15.0:
                break
            joint_mask &= E[idx]
            joint_th = next_th
            if step in (3, 5, 8, 12, 16) or next_th * N_SAMPLES < 50.0:
                emp_cnt = int(joint_mask.sum())
                exp_cnt = joint_th * N_SAMPLES
                joint_report.append(f"s={step}: emp={emp_cnt}/exp={exp_cnt:.1f} (ratio={emp_cnt/exp_cnt:.3f})")

        # Print summary
        print(f"=== k={k:4d}, r={r:3d} (#primes={P}, active={int(active.sum())}, pairs={n_pairs}) ===")
        print(f"  Marginals: max|emp-th|={max_abs_diff:.5f}, max|z|={max_z:.2f} at p={ps[worst_idx]} (emp={p_emp[worst_idx]:.5f}, th={p_th[worst_idx]:.5f})")
        print(f"  Pairwise corr: max|r|={max_corr:.5f} at ({act_ps[wi]}, {act_ps[wj]}), pairs>4sigma={n_exc_4s}/{n_pairs}")
        # Check top 5 correlations if any exceed 4sigma
        if n_exc_4s > 0:
            iu = np.triu_indices(corr.shape[0], k=1)
            vals = corr[iu]
            top = np.argsort(-np.abs(vals))[:5]
            top_str = ", ".join(f"({act_ps[iu[0][t]]},{act_ps[iu[1][t]]}):{vals[t]:+.4f}" for t in top)
            print(f"  Top correlations: {top_str}")
        if joint_report:
            print(f"  Joint (tightest primes): " + " | ".join(joint_report[-4:]))
        print()


if __name__ == "__main__":
    main()
