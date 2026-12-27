# erdos-1093 — Exhaustive Deficiency Table to `k ≤ 200`, Lean 4 Proofs & Heuristic Analysis

Computational, formal, and heuristic partial results for **[Erdős Problem #1093](https://www.erdosproblems.com/1093)** (*good* binomial coefficients and their deficiency $d(n, k)$), extending the published tables of Erdős–Lacampagne–Selfridge (1993, $k \le 101$) and BitterLemma (`github.com/bitterlemma/erdos-1093`, 17 Aug 2026, $k \le 160$) to a **complete, contiguous exhaustive classification for all $2 \le k \le 200$ and all $n \ge 2k$**.

> **Not claimed:** Neither headline infinitary question of Erdős #1093 is settled here. Part (i) (*infinitely many $d = 1$?*) and Part (ii) (*finitely many $d > 1$?*) both remain open.
>
> **Prior publication note:** Our 185-pair table for $2 \le k \le 200$ (including the four entries at $k = 161, 162, 190$) is **identical** to the table previously published by [`janjarosz05/0kwas`](https://github.com/janjarosz05/0kwas) on 29 November 2026. It is therefore an **independent reproduction**, not a new discovery.
>
> Public review on Erdős Problem a Day: [`https://erdosproblemaday.com/submission/ca2etj`](https://erdosproblemaday.com/submission/ca2etj) (verdict: **`PARTIAL`** — correct independent reproduction, not a new result).

---

## Headline Results

1. **Complete exhaustive classification for $2 \le k \le 200$, all $n \ge 2k$:**
   - **185** good binomial coefficients with $d(n,k) \ge 1$: **169** with $d = 1$, **16** with $d \ge 2$.
   - Reproduces **every** prior control exactly:
     - **ELS93 ($k \le 101$):** 175 entries with $n \ge 2k$ (+ $(7,4)$ = **176**).
     - **Barreto ($n \le 10^5, n \ge 2k$):** 58 ($d=1$), 8 ($d=2$), 6 ($d=3$), 1 ($d=4$), 1 ($d=9$) = **74**.
     - **BitterLemma ($k \le 160$):** 181 entries with $n \ge 2k$ (+ $(7,4)$ = **182**), including all 6 entries in $102 \le k \le 160$ digit-for-digit.
   - **Zero** good binomial coefficients with $d \ge 2$ exist for $43 \le k \le 200$.
   - **Four entries** in $161 \le k \le 200$ (all $d = 1$; note the two pairs share $m$, and both $k = 190$ entries exceed `u128`; independently reproduces [`janjarosz05/0kwas`](https://github.com/janjarosz05/0kwas), published 29 Nov 2026):

| $k$ | $n$ | digits | $r = n - m$ | $r/k$ | Lean 4 (`Erdos1093Proof.lean`) |
|---:|---|---:|---:|---:|---|
| **161** | `4850318488529659520035327155022817` | 34 | 80 | 0.497 | `witness_k161` (std axioms) |
| **162** | `4850318488529659520035327155022818` | 34 | 81 | 0.500 | `witness_k162` (std axioms) |
| **190** | `6617519208464295037527782616318420102084094` | 43 | 94 | 0.495 | `witness_k190_r94` (std axioms) |
| **190** | `6617519208464295037527782616318420102084095` | 43 | 95 | 0.500 | `witness_k190_r95` (std axioms) |

2. **Standalone Lean 4.37.1 formalization ([`Erdos1093Proof.lean`](Erdos1093Proof.lean)):**
   - Pure `Init` (zero Mathlib, zero `sorry`, zero `native_decide`), only standard axioms `[propext, Classical.choice, Quot.sound]`.
   - Proves the core Legendre carry bound (`legendre_carry_bound`, `theorem_a_exponent_bound`), full soundness/completeness bridges from executable `Bool` checks to `Prop`-level specs (`GoodValuationSpec`, `UniqueSmoothSpec`), and all four witness theorems above.
   - *(Scope note: does not import Mathlib or prove the bridge to `Nat.choose` / `Nat.smoothNumbers` in `reference_1093.lean`.)*

3. **Heuristic analysis — odd-$m$ resonance and the "false desert":**
   - Uncorrelated model gives $C_{\text{naive}} \approx -0.09538 < 0$, while the exact Theorem B+ / ELS93 Lemma 2 correlated model at $r = \lfloor k/2 \rfloor$ gives **`C_mid ≈ +0.043673 > 0`** because odd $m = \lfloor k/p \rfloor$ admits $p \mid m$ with upper-digit fraction $\to 1$.
   - A large negative second-order term ($C_2 \approx -0.238$), small primes ($p \le \sqrt{k}$), and $(1 - m/p)$ suppress $E_{\text{mid}}(k)$ down to $\sim 10^{-23}$ around $k = 10^4$ before crossing $1$ around $k \approx 105{,}000\text{–}120{,}000$.
   - Supported by a 200,000-sample Monte Carlo prime-independence check (`0` pairs $> 4\sigma$ at $k \in \{100, 150, 300, 1000\}$).

---

## Repository Contents

| File | Purpose |
|---|---|
| [`REPORT.md`](REPORT.md) | Full technical write-up with epistemic labels `(a)/(b)/(c)/(d)` and citations |
| [`reference_1093.lean`](reference_1093.lean) | Verbatim authoritative statement from `google-deepmind/formal-conjectures` |
| [`Erdos1093Proof.lean`](Erdos1093Proof.lean) | Pure Lean 4.37.1 proof of carry bound, soundness bridges, and 4 new witnesses |
| [`search_1093.cpp`](search_1093.cpp) | Multi-threaded C++ solver (ELS93 Lemma 2 + Theorem B+ + exact MITM mod $Q$ + GMP check) |
| [`audit_independent.cpp`](audit_independent.cpp) | Zero-shared-code GMP-only audit solver (no `U512`, no MITM) |
| [`verify_1093.py`](verify_1093.py) | Independent direct-definition Python verifier with 18 pos/neg controls |
| [`verify_all.py`](verify_all.py) | Batch re-verifier producing consolidated CSV/JSON datasets |
| [`crosscheck_small.py`](crosscheck_small.py) | Brute-force verification of Theorems A, B+, and Kummer mod $p^{e_p+1}$ ($k = 2 \dots 12$) |
| [`heuristic_analysis.py`](heuristic_analysis.py) | Correlated heuristic vs empirical calibration ($k = 2 \dots 2000$) |
| [`asymptotic_analysis.py`](asymptotic_analysis.py) | Exact $C_{\text{mid}}$, $C_2$, $C(\alpha)$ offset profile, PNT-debiased convergence, crossover |
| [`audit_heuristic_mc.py`](audit_heuristic_mc.py) | Monte Carlo prime-independence & correlation audit |
| [`results_exhaustive_k2_200.csv`](results_exhaustive_k2_200.csv) / `.json` | Complete verified dataset for all $2 \le k \le 200$, $n \ge 2k$ (185 rows) |
| [`heuristic_table.csv`](heuristic_table.csv) | Tabulated heuristic values ($k = 2 \dots 2000$) |
| [`cold_refutation_prompt.txt`](cold_refutation_prompt.txt) | Self-contained prompt for cross-provider adversarial refutation |

---

## Quickstart Reproduction

Requires `g++`, `libgmp-dev`, `python3` (`numpy`, `scipy`), and optionally Lean 4.37.1 (`elan`).

```bash
python3 verify_1093.py --test
python3 crosscheck_small.py
python3 verify_all.py results_exhaustive_k2_200.csv

g++ -O3 -march=native -pthread search_1093.cpp -o search_1093_v3 -lgmp
./search_1093_v3 1 2 200 16 repro_k2_200.csv
python3 verify_all.py repro_k2_200.csv

g++ -O3 -pthread audit_independent.cpp -o audit_independent -lgmp
./audit_independent A 59 72 16 audit_A_59_72.csv
./audit_independent B 100 48 52 16

python3 audit_heuristic_mc.py
python3 asymptotic_analysis.py
lean Erdos1093Proof.lean
```

---

## Attribution

Prepared with AI assistance (Google Antigravity — Gemini Neon High for planning, execution, and read-only adversarial subagent audit; Gemini Helium High for initial scoping). Primary mathematical sources: ELS (1988, 1993), Kevin Barreto (forum comment, 16 Dec 2025), BitterLemma (`github.com/bitterlemma/erdos-1093`, 17 Aug 2026), [`janjarosz05/0kwas`](https://github.com/janjarosz05/0kwas) (29 Nov 2026, prior publication of the $k \le 200$ table), and Google DeepMind's `formal-conjectures`. All reported results should be reviewed and owned by the human submitter before posting.
