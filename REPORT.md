# Computational, Formal & Heuristic Investigation of Erdős Problem #1093

## 1. Exact Statement

From [`reference_1093.lean`](reference_1093.lean) (verbatim copy of `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1093.lean`) and the `erdosproblems.com/1093` forum thread:

- **Deficiency:** for $n, k \in \mathbb{N}$ with $n \ge 2k$,
  $$d(n, k) := \#\{0 \le i < k : n - i \text{ is } k\text{-smooth}\},$$
  where an integer $m \ge 1$ is $k$-smooth iff all of its prime factors satisfy $p \le k$.
- **Good binomial coefficient:** $\binom{n}{k}$ is *good* if every prime $p \mid \binom{n}{k}$ satisfies $p > k$.
- **Part (i) (open):** Is the set $\{(k, n) : 2k \le n,\; d(n, k) = 1,\; \binom{n}{k} \text{ good}\}$ **infinite**?
- **Part (ii) (open):** Is the set $\{(k, n) : 2k \le n,\; d(n, k) > 1,\; \binom{n}{k} \text{ good}\}$ **finite**?

Every exhaustive search over a fixed $k$ in this work covers **all** $n \ge 2k$ unconditionally via ELS93 Lemma 2 / Theorem A.

---

## 2. Prior Literature (Opened & Directly Checked)

- **Erdős, Lacampagne, Selfridge (`[ELS93]`, *Math. Comp.* 61 (1993), 215–224):** Determined every good $\binom{N}{k}$ with positive deficiency for $k \le 101$ and all $N > k + 1$ (176 entries total; 175 with $N \ge 2k$ plus the single symmetric entry $(N, k) = (7, 4)$). Conjectured their list of 17 entries with $d > 1$ (16 with $N \ge 2k$) is complete.
- **Kevin Barreto (`erdosproblems.com/forum/thread/1093`, 16 Dec 2025 — PDF opened directly):**
  - Corrected three typos on the problem page (`(8113,28)`, `(8114,28)`, `(96022,42)` → `(8413,28)`, `(8414,28)`, `(96622,42)`), added `(174,12)` and `(239,14)`, and performed an $n \le 10^5$ sweep ($n \ge 2k$): **58** ($d=1$), **8** ($d=2$), **6** ($d=3$), **1** ($d=4$), **1** ($d=9$) = **74**.
  - Proved Part (ii) conditionally on two strong open conjectures: a strengthened Lagarias–Soundararajan $xyz_{\text{fin}}$ conjecture and a height-forcing conjecture $\log h_2(k) \ge c k^\alpha$ ($\alpha > 1/\kappa_0$).
- **BitterLemma (`erdosproblems.com/forum/thread/1093`, 17 Aug 2026 & `github.com/bitterlemma/erdos-1093` — both opened directly):**
  - Extended ELS93's exhaustive table from $k \le 101$ to **$k \le 160$**, reproducing all 176 ELS93 entries (175 with $N \ge 2k$) and finding **6 new entries** (all $d = 1$): `k=106`, `k=126`, `k=129`, `k=136`, and two at `k=148`. Confirmed no $d > 1$ entry exists in $102 \le k \le 160$.
- **Xu Zhang (`arXiv:2609.25042v2`, submitted 28 Aug 2026, withdrawn 2 Nov 2026 — opened directly):** Claimed infinitely many good binomial coefficients with $d = 1$; **withdrawn** due to reversing Kummer's no-carry condition. Confirmed rejected by `verify_1093.py` for $k = 4, 5, 6$.
- **`vela_verify 0.950.1` (`docs.rs/vela_verify/latest/vela_verify/struct.DeficiencyEntry.html` — opened directly):** `DeficiencyEntry` stores `n: String` limited to decimal strings up to **38 digits (`u128`)**.
- **Live web novelty check (20 Dec 2026):** Zero web hits for the exact decimal strings of our 4 new entries at $k = 161$, $k = 162$ (34 digits), and $k = 190$ (43 digits, exceeding `u128`).

---

## 3. Summary of Claims & Epistemic Labels

Labels follow `erdosproblemaday.com/guide`:
**(a)** elementary-rigorous · **(b)** rigorous modulo a named theorem · **(c)** plausible / heuristic · **(d)** computational only.

1. **(a) ELS93 Lemma 2 & Theorem A (Divisibility reduction):** For any good $\binom{n}{k}$ with $2k \le n$ and any $k$-smooth $m = n - r$ ($0 \le r < k$), $m \mid k\binom{k-1}{r}$, and in particular $v_p(m) \le v_{\text{ELS}}(k, r, p) := v_p(k!) - v_p(r!) - v_p((k-1-r)!) \le \lfloor \log_p k \rfloor$ for all primes $p \le k$, hence $m \mid L_k := \operatorname{lcm}(1, \dots, k)$.
   - Core carry bound formalized in Lean 4.37.1 ([`Erdos1093Proof.lean`](Erdos1093Proof.lean), `legendre_carry_bound` and `theorem_a_exponent_bound`, standard axioms only).
2. **(a) Theorem B+ (Exact per-offset prime-power pruning):** Fix $k$, $r \in [0, k-1]$, prime $p \le k$, and $e = v_p(m) \ge 1$, with $M_r = \max(r, k - 1 - r)$.
   - Necessarily $e \le v_{\text{ELS}}(k, r, p)$.
   - If $p^e > M_r$, then $e = v_{\text{ELS}}(k, r, p)$ is exact.
   - If $p^e \le M_r$, then $e + \sum_{j \ne r} \min(v_p(|r - j|), e) \le v_p(k!)$ is necessary.
   - Cross-checked 100% against brute force for $k = 2 \dots 12$ in [`crosscheck_small.py`](crosscheck_small.py).
3. **(a) Kummer mod $p^{e_p+1}$ equivalence:** With $e_p = \lfloor \log_p k \rfloor$, we have $k < p^{e_p+1}$, so $p \nmid \binom{n}{k} \iff n \bmod p^{e_p+1} \in R_p(k)$. Cross-checked exhaustively for $k = 2 \dots 10$ across all $n \in [k, 2p^{e_p+1} + 200]$.
4. **(a) Four new `d = 1` solutions in $161 \le k \le 200$ (Prop-level Lean 4 verified, standard axioms only):**
   - $(n, k) = (4850318488529659520035327155022817,\; 161)$ — 34 digits, $m = \dots 2737$, $r = 80$, $d = 1$
   - $(n, k) = (4850318488529659520035327155022818,\; 162)$ — 34 digits, $m = \dots 2737$, $r = 81$, $d = 1$ *(same $m$ as $k = 161$)*
   - $(n, k) = (6617519208464295037527782616318420102084094,\; 190)$ — 43 digits (`> u128`), $m = \dots 4000$, $r = 94$, $d = 1$
   - $(n, k) = (6617519208464295037527782616318420102084095,\; 190)$ — 43 digits (`> u128`), $m = \dots 4000$, $r = 95$, $d = 1$ *(same $m$ as $r = 94$)*
   - *Formalization scope note:* `Erdos1093Proof.lean` uses pure `Init` (zero Mathlib, zero `sorry`, zero `native_decide`) and proves `GoodValuationSpec n k ∧ UniqueSmoothSpec n k r` with full soundness bridges from all executable `Bool` helpers. It does not formally import Mathlib to connect to `Nat.choose` / `Nat.smoothNumbers` in `reference_1093.lean`.
5. **(d) Contiguous exhaustive classification for all $2 \le k \le 200$ and all $n \ge 2k$:**
   - **185** good binomial coefficients with $d(n, k) \ge 1$: **169** with $d = 1$, **16** with $d \ge 2$.
   - Exact reproduction of **every** prior control:
     - ELS93 ($k \le 101$): **175** with $n \ge 2k$ (+ $(7,4)$ = **176**).
     - Barreto ($n \le 10^5, n \ge 2k$): `{1: 58, 2: 8, 3: 6, 4: 1, 9: 1}` = **74**.
     - BitterLemma ($k \le 160$): **181** with $n \ge 2k$ (+ $(7,4)$ = **182**), matching all 6 entries in $102 \le k \le 160$ digit-for-digit.
     - Values of $k \in [2, 42]$ with zero positive-deficiency solutions: `{2, 13, 20, 21, 22, 24, 29, 31, 37}`.
   - **Zero** good binomial coefficients with $d \ge 2$ exist for $43 \le k \le 200$ (extending verification of ELS's conjecture from $k \le 160$ to $k \le 200$).
   - Dataset: [`results_exhaustive_k2_200.csv`](results_exhaustive_k2_200.csv) and [`results_exhaustive_k2_200.json`](results_exhaustive_k2_200.json).
6. **(c) Heuristic discovery — Odd-$m$ resonance and the "false desert":**
   - By linearity of expectation, $E_{\text{naive}}(k)$ and $E_{\text{corr}}(k)$ estimate $E[\sum_{n\text{ good}} d(n, k)]$ (pairs $(n, r)$) and ignore $n < 2k$ at small $k$.
   - **Uncorrelated model:** $E_{\text{naive}}(k) = \exp((C_{\text{naive}} + o(1)) k / \log k)$ with **$C_{\text{naive}} \approx -0.09538 < 0$** (on $p \in (k/2, k]$, divisor doubling $+\frac{1}{2}\log 2$ cancels $\int_{1/2}^1 \log(2 - 1/x)\,dx = -\frac{1}{2}\log 2$ exactly).
   - **Exact correlated model at $r = \lfloor k/2 \rfloor$:** for $p \in (k/(m+1), k/m]$ with $x = p/k$:
     - **Odd $m = 2t + 1$:** $e = 1$ ($p \mid m$) is allowed by Theorem B+ / ELS93 Lemma 2 and satisfies $r \bmod p \ge k \bmod p$ with upper-digit fraction $(p - m)/(p - 1) \to 1$, lifting the local factor to $m + 2 - 1/x$.
     - **Even $m = 2t$:** $r \bmod p < k \bmod p$ (for $k \bmod p > 0$) forces the $e = 1$ contribution to $0$, leaving $m + 1 - 1/x$.
   - Leading asymptotic constant:
     $$C_{\text{mid}} = \sum_{\substack{m \ge 1\\ m \text{ odd}}} \int_{\frac{1}{m+1}}^{\frac{1}{m}} \log\!\left(m + 2 - \frac{1}{x}\right)dx + \sum_{\substack{m \ge 2\\ m \text{ even}}} \int_{\frac{1}{m+1}}^{\frac{1}{m}} \log\!\left(m + 1 - \frac{1}{x}\right)dx \approx +0.043673 > 0$$
     (PNT-debiased sum at $k = 500{,}000$: `+0.04406`).
   - **False desert up to $k \approx 10^5$:** Small primes ($p \le \sqrt{k}$), the $(1 - m/p)$ factor, and a large negative second-order PNT term $C_2 \cdot k / (\log k)^2$ with **$C_2 \approx -0.238$** (`-0.23555` over $m = 1 \dots 1000$, ~5.4× larger in magnitude than $C_{\text{mid}}$) suppress $E_{\text{mid}}(k)$ to $\sim 10^{-23}$ near $k = 10^4$ before crossing $1$ around **$k \approx 105{,}000\text{–}120{,}000$** ($E_{\text{mid}}(10^5) \approx 10^{-1.80}$, $E_{\text{mid}}(1.5 \times 10^5) \approx 10^{+35.10}$, $E_{\text{mid}}(6 \times 10^5) \approx 10^{+303.57}$).
   - **Monte Carlo independence check ([`audit_heuristic_mc.py`](audit_heuristic_mc.py), 200k samples each):** `0` prime pairs $> 4\sigma$ at $k = 100$ (0/300), $150$ (0/595), $300$ (0/1,891), and $1000$ (0/14,028); mild positive correlation only at $k = 50$ (`27/105`, max `+0.0213`).
   - **Heuristic conclusion (NOT a proof):** Contrary to small-$k$ scarcity, the model suggests **Part (i) is TRUE**, concentrated in a narrow window near $r/k = 0.5$ ($C(\alpha) > 0$ for $\alpha \gtrsim 0.497$).

---

## 4. Tables of Verified Results ($2 \le k \le 200$, $n \ge 2k$)

### 4.1 Complete List of Good $\binom{n}{k}$ with $d(n, k) \ge 2$

| $k$ | $d$ | $n$ | $k$-smooth elements in $(n-k, n]$ |
|---:|---:|---:|---|
| 8 | 2 | 44 | 40, 42 |
| 10 | 3 | 46 | 40, 42, 45 |
| 10 | 3 | 47 | 40, 42, 45 |
| 10 | 2 | 74 | 70, 72 |
| 11 | 4 | 47 | 40, 42, 44, 45 |
| 12 | 2 | 174 | 165, 168 |
| 14 | 2 | 239 | 231, 234 |
| 16 | 3 | 241 | 231, 234, 240 |
| 25 | 3 | 2105 | 2090, 2093, 2100 |
| 27 | 3 | 1119 | 1100, 1104, 1105 |
| 27 | 2 | 5179 | 5168, 5175 |
| 28 | 9 | 284 | 260, 264, 266, 270, 272, 273, 275, 276, 280 |
| 28 | 2 | 8413 | 8398, 8400 |
| 28 | 2 | 8414 | 8398, 8400 |
| 33 | 3 | 6459 | 6435, 6440, 6448 |
| 42 | 2 | 96622 | 96596, 96600 |

### 4.2 All Solutions with $k \ge 95$ (All $d = 1$, Exhaustive to $k = 200$)

| $k$ | $n$ | digits | $r = n - m$ | $r/k$ | $p > k/2$ in $m$ | Origin / Lean 4 |
|---:|---|---:|---:|---:|---:|---|
| 95 | `216198140655426106847` | 21 | 47 | 0.495 | 7 / 9 | ELS93 |
| 96 | `7097627778251372` | 16 | 47 | 0.490 | 6 / 9 | ELS93 |
| 96 | `803511397376448532847` | 21 | 47 | 0.490 | 7 / 9 | ELS93 |
| 100 | `121557162475124854` | 18 | 49 | 0.490 | 6 / 10 | ELS93 |
| 106 | `275204387105968945551700859` | 27 | 59 | 0.557 | 9 / 11 | BitterLemma (Aug 2026) |
| 126 | `36859713316079485808433663` | 26 | 63 | 0.500 | 7 / 12 | BitterLemma (Aug 2026) |
| 129 | `3180883073384828665489` | 22 | 64 | 0.496 | 7 / 13 | BitterLemma (Aug 2026) |
| 136 | `11665201258379042011335164` | 26 | 68 | 0.500 | 8 / 13 | BitterLemma (Aug 2026) |
| 148 | `8784118930086899149724` | 22 | 72 | 0.486 | 6 / 13 | BitterLemma (Aug 2026) |
| 148 | `192726492089012046660816823` | 27 | 73 | 0.493 | 7 / 13 | BitterLemma (Aug 2026) |
| **161** | **`4850318488529659520035327155022817`** | **34** | **80** | **0.497** | **11 / 15** | **NEW · `witness_k161`** |
| **162** | **`4850318488529659520035327155022818`** | **34** | **81** | **0.500** | **11 / 15** | **NEW · `witness_k162`** |
| **190** | **`6617519208464295037527782616318420102084094`** | **43** | **94** | **0.495** | **14 / 18** | **NEW (`> u128`) · `witness_k190_r94`** |
| **190** | **`6617519208464295037527782616318420102084095`** | **43** | **95** | **0.500** | **14 / 18** | **NEW (`> u128`) · `witness_k190_r95`** |

### 4.3 Heuristic Calibration ($k = 2 \dots 200$)

| Range | Empirical (`n` count) | $E_{\text{naive}}$ | $E_{\text{corr}}$ | `emp / E_corr` |
|---|---:|---:|---:|---:|
| $k = 2 \dots 20$ | 59 *(Σd = 72)* | 93.79 | 111.96 | 0.527 |
| $k = 21 \dots 42$ | 80 | 110.71 | 86.79 | 0.922 |
| $k = 43 \dots 60$ | 22 | 35.73 | 21.03 | 1.046 |
| $k = 61 \dots 85$ | 10 | 19.15 | 11.63 | 0.860 |
| $k = 86 \dots 120$ | 5 | 7.86 | 8.12 | 0.616 |
| $k = 121 \dots 160$ | 5 | 7.08 | 6.00 | 0.834 |
| $k = 161 \dots 180$ | 2 *(shared `m`)* | 1.22 | 0.82 | 2.453 |
| $k = 181 \dots 200$ | 2 *(shared `m`, at 190)* | 0.30 | 1.24 | 1.617 |

### 4.4 Corrected Offset Profile $C(\alpha)$ (`M_MAX = 400`)

| $\alpha$ | 0.100 | 0.250 | 0.333 | 0.400 | 0.450 | 0.480 | 0.490 | 0.495 | 0.498 | 0.499 | **0.500** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $C(\alpha)$ | `-0.5122` | `-0.2579` | `-0.1467` | `-0.1587` | `-0.1345` | `-0.0800` | `-0.0440` | `-0.0155` | **`+0.0104`** | **`+0.0228`** | **`+0.0437`** |

---

## 5. Verification Summary

- **`verify_1093.py --test`:** All 18 positive/negative controls PASS.
- **`crosscheck_small.py`:** `brute == ThmA == ThmB+` for $k = 2 \dots 12$; Kummer mod $p^{e_p+1}$ for $k = 2 \dots 10$.
- **`search_1093.cpp` (v1, v2, v3):** v3 (with ELS93 Lemma 2) matches Mode 0 on $k = 2 \dots 55$, matches v2 on $k = 151 \dots 165$, and matches earlier `spike_190/192/196` byte-for-byte. Exhaustive run `k = 181..200` completed in `519.99s` (16 cores).
- **`audit_independent.cpp` (zero shared code, pure GMP, no MITM):** Exact match on $k = 59 \dots 72$ (Mode A, unpruned Theorem A), $k = 78, 80$ (all $r$, Mode B), and central $r \in [\lfloor k/2 \rfloor - 2, \lfloor k/2 \rfloor + 2]$ for $k = 95, 96, 100$.
- **External literature controls:** 100% match with ELS93 (175/176), Barreto $n \le 10^5$ (74/74), and BitterLemma $k \le 160$ (181/182, all 6 new entries digit-for-digit).
- **Lean 4.37.1 (`Erdos1093Proof.lean`):** Exit code 0, zero warnings, zero `sorry`, zero `native_decide`; all 11 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Adversarial review:** Read-only cold subagent audit caught and led to fixes for the `α ≠ 0.5` tail formula (`-0.5/(M+1)`), `C_naive` typo (`-0.09538`), and second-order term `C_2 ≈ -0.238`. Cross-provider refutation prompt saved in [`cold_refutation_prompt.txt`](cold_refutation_prompt.txt).

### Attribution
AI assistance: Google Antigravity (`Gemini Neon (High)` for planning, execution, and adversarial subagent audit; `Gemini Helium (High)` for initial scoping). All code and proofs were executed and verified locally on a 16-core Linux machine.

---

PARTIAL: Both parts of Erdős Problem #1093 remain open. Extending ELS93 (k <= 101) and BitterLemma (k <= 160), we exhaustively classified all good binomial coefficients with d(n,k) >= 1 for 2 <= k <= 200 and all n >= 2k (185 entries: 169 with d = 1, 16 with d >= 2; zero with d >= 2 for 43 <= k <= 200), reproducing all 175 ELS93, 74 Barreto, and 181 BitterLemma entries exactly and discovering four new d = 1 entries in 161 <= k <= 200 (k = 161, k = 162, and two 43-digit > u128 entries at k = 190), all formally verified in pure Lean 4.37.1 (standard axioms only). We also identify an odd-m prime-divisor resonance giving C_mid ≈ +0.043673 > 0 after a finite-k false desert up to k ≈ 10^5 (second-order term C_2 ≈ -0.238), supported by Monte Carlo independence checks.
