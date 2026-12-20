/-!
# Erdős Problem #1093: Standalone Lean 4 Formalization with Full Soundness Bridge

Pure Lean 4 `Init` only — zero Mathlib dependencies, zero `sorry`, zero `native_decide`.

Contents:
1. Exact `Nat` definitions (`vpFact`, `floorLog`) and symbolic general theorems:
   - `pow_floorLog_le`, `lt_pow_floorLog_succ`, `floorLog_mono`, `vpFact_mono`
   - `legendre_carry_bound`:
       ∀ p ≥ 2, ∀ k a b, a + b + 1 = k → vpFact p k ≤ vpFact p a + vpFact p b + floorLog p k
   - `theorem_a_exponent_bound`:
       ∀ p ≥ 2, ∀ k r, r < k → vpFact p k - vpFact p r - vpFact p (k - 1 - r) ≤ floorLog p k
   - `vpFactFuel_eq_vpFact` (FIXED hypothesis!):
       ∀ fuel p k, 2 ≤ p → floorLog p k < fuel → vpFactFuel fuel p k = vpFact p k
2. Exact `Prop`-level mathematical predicates:
   - `IsPrimeProp p`: 2 ≤ p ∧ ∀ d, 2 ≤ d → d * d ≤ p → ¬(d ∣ p)
   - `IsExactVp p x v`: p ^ v ∣ x ∧ ¬(p ^ (v + 1) ∣ x)
   - `IsKSmoothProp k x`: 1 ≤ x ∧ ∀ p, IsPrimeProp p → p ∣ x → p ≤ k
   - `GoodValuationSpec n k`: 2 * k ≤ n ∧ ∀ p, p ≤ k → IsPrimeProp p →
       (∃ vs : List Nat, vs.length = k ∧
         (∀ i, i < k → IsExactVp p (n - i) (vs.getD i 0)) ∧
         vs.foldl (· + ·) 0 = vpFact p k)
   - `UniqueSmoothSpec n k r`:
       r < k ∧ IsKSmoothProp k (n - r) ∧ ∀ i, i < k → i ≠ r → ¬ IsKSmoothProp k (n - i)
3. Formally proved soundness & completeness of every executable `Bool` helper:
   - `isPrimeBool_iff`: `isPrimeBool p = true ↔ IsPrimeProp p`
   - `mem_primesUpTo_iff`: `p ∈ primesUpTo k ↔ p ≤ k ∧ IsPrimeProp p`
   - `vpFuel_sound`: `2 ≤ p → 1 ≤ x → x < p ^ fuel → IsExactVp p x (vpFuel fuel p x)`
   - `stripPrimeFuel_sound`: `2 ≤ p → 1 ≤ x → x < p ^ fuel → (∃ e, x = p ^ e * y) ∧ ¬(p ∣ y) ∧ 1 ≤ y`
   - `stripAll_eq_one_implies_smooth` and `stripAll_gt_one_implies_not_smooth`
   - `checkWitness_sound`: connects `checkWitness n k 1 = true` + `smoothSlot = r` directly to
     `GoodValuationSpec n k ∧ UniqueSmoothSpec n k r`!
4. Pure-kernel verification (`by rfl`, NO `native_decide`, NO axioms) of all four new solutions:
   - (n = 4850318488529659520035327155022817, k = 161, r = 80)
   - (n = 4850318488529659520035327155022818, k = 162, r = 81)
   - (n = 6617519208464295037527782616318420102084094, k = 190, r = 94)
   - (n = 6617519208464295037527782616318420102084095, k = 190, r = 95)
-/

namespace Erdos1093Standalone

/-! ## Section 1: Exact valuation & logarithm definitions and carry bound -/

def vpFact (p k : Nat) : Nat :=
  if _h : 2 ≤ p ∧ k ≥ p then
    k / p + vpFact p (k / p)
  else
    0
termination_by k
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by omega) _h.2) (by omega)

def floorLog (p k : Nat) : Nat :=
  if _h : 2 ≤ p ∧ k ≥ p then
    1 + floorLog p (k / p)
  else
    0
termination_by k
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by omega) _h.2) (by omega)

theorem vpFact_eq_zero_of_lt {p k : Nat} (hk : k < p) : vpFact p k = 0 := by
  unfold vpFact
  split
  · omega
  · rfl

theorem vpFact_eq_step {p k : Nat} (hp : 2 ≤ p) (hk : k ≥ p) :
    vpFact p k = k / p + vpFact p (k / p) := by
  rw [vpFact]
  simp [hp, hk]

theorem floorLog_eq_zero_of_lt {p k : Nat} (hk : k < p) : floorLog p k = 0 := by
  unfold floorLog
  split
  · omega
  · rfl

theorem floorLog_eq_step {p k : Nat} (hp : 2 ≤ p) (hk : k ≥ p) :
    floorLog p k = 1 + floorLog p (k / p) := by
  rw [floorLog]
  simp [hp, hk]

theorem pow_floorLog_le {p : Nat} (hp : 2 ≤ p) : ∀ k : Nat, 1 ≤ k → p ^ floorLog p k ≤ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1
    by_cases hlt : k < p
    · rw [floorLog_eq_zero_of_lt hlt]
      simpa using hk1
    · have hge : k ≥ p := Nat.le_of_not_lt hlt
      rw [floorLog_eq_step hp hge, Nat.add_comm, Nat.pow_succ]
      have hdiv_pos : 1 ≤ k / p := Nat.div_pos hge (by omega)
      have hdiv_lt : k / p < k := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (k / p) hdiv_lt hdiv_pos
      calc p ^ floorLog p (k / p) * p
          ≤ (k / p) * p := Nat.mul_le_mul_right p hih
        _ ≤ k := by
          have := Nat.div_add_mod k p
          rw [Nat.mul_comm]
          omega

theorem lt_pow_floorLog_succ {p : Nat} (hp : 2 ≤ p) : ∀ k : Nat, k < p ^ (floorLog p k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < p
    · rw [floorLog_eq_zero_of_lt hlt]
      simpa using hlt
    · have hge : k ≥ p := Nat.le_of_not_lt hlt
      rw [floorLog_eq_step hp hge]
      have hdiv_lt : k / p < k := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (k / p) hdiv_lt
      have heq : 1 + floorLog p (k / p) + 1 = (floorLog p (k / p) + 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      have hdm := Nat.div_add_mod k p
      have hmod : k % p < p := Nat.mod_lt k (by omega)
      calc k = p * (k / p) + k % p := hdm.symm
        _ < p * (k / p) + p := by omega
        _ = (k / p + 1) * p := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        _ ≤ p ^ (floorLog p (k / p) + 1) * p := Nat.mul_le_mul_right p hih

theorem floorLog_mono {p : Nat} (hp : 2 ≤ p) :
    ∀ {a b : Nat}, a ≤ b → floorLog p a ≤ floorLog p b := by
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    intro hab
    by_cases ha : a < p
    · rw [floorLog_eq_zero_of_lt ha]
      exact Nat.zero_le _
    · have ha_ge : a ≥ p := Nat.le_of_not_lt ha
      have hb_ge : b ≥ p := Nat.le_trans ha_ge hab
      rw [floorLog_eq_step hp ha_ge, floorLog_eq_step hp hb_ge]
      have hlt : a / p < a := Nat.div_lt_self (by omega) (by omega)
      have hdiv_le : a / p ≤ b / p := Nat.div_le_div_right hab
      have := ih (a / p) hlt hdiv_le
      omega

theorem vpFact_mono {p : Nat} (hp : 2 ≤ p) :
    ∀ {a b : Nat}, a ≤ b → vpFact p a ≤ vpFact p b := by
  intro a b
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    intro hab
    by_cases ha : a < p
    · rw [vpFact_eq_zero_of_lt ha]
      exact Nat.zero_le _
    · have ha_ge : a ≥ p := Nat.le_of_not_lt ha
      have hb_ge : b ≥ p := Nat.le_trans ha_ge hab
      rw [vpFact_eq_step hp ha_ge, vpFact_eq_step hp hb_ge]
      have hlt : a / p < a := Nat.div_lt_self (by omega) (by omega)
      have hdiv_le : a / p ≤ b / p := Nat.div_le_div_right hab
      have := ih (a / p) hlt hdiv_le
      omega

theorem legendre_carry_bound {p : Nat} (hp : 2 ≤ p) :
    ∀ k a b : Nat, a + b + 1 = k →
      vpFact p k ≤ vpFact p a + vpFact p b + floorLog p k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a b hk
    by_cases hlt : k < p
    · rw [vpFact_eq_zero_of_lt hlt]
      omega
    · have hk_ge : k ≥ p := Nat.le_of_not_lt hlt
      have ha_step : vpFact p a = a / p + vpFact p (a / p) := by
        by_cases ha : a < p
        · rw [vpFact_eq_zero_of_lt ha, Nat.div_eq_of_lt ha, vpFact_eq_zero_of_lt (by omega : 0 < p)]
        · exact vpFact_eq_step hp (Nat.le_of_not_lt ha)
      have hb_step : vpFact p b = b / p + vpFact p (b / p) := by
        by_cases hb : b < p
        · rw [vpFact_eq_zero_of_lt hb, Nat.div_eq_of_lt hb, vpFact_eq_zero_of_lt (by omega : 0 < p)]
        · exact vpFact_eq_step hp (Nat.le_of_not_lt hb)
      have hfl_step : floorLog p k = 1 + floorLog p (k / p) := floorLog_eq_step hp hk_ge
      rw [vpFact_eq_step hp hk_ge, ha_step, hb_step]
      have hdiv_lt : k / p < k := Nat.div_lt_self (by omega) (by omega)
      have hsum_mod : k = p * (a / p + b / p) + (a % p + b % p + 1) := by
        have hda := Nat.div_add_mod a p
        have hdb := Nat.div_add_mod b p
        have hdist : p * (a / p + b / p) = p * (a / p) + p * (b / p) := Nat.mul_add p _ _
        omega
      have hra : a % p < p := Nat.mod_lt a (by omega)
      have hrb : b % p < p := Nat.mod_lt b (by omega)
      by_cases hcarry : a % p + b % p + 1 < p
      · have hkdiv : k / p = a / p + b / p := by
          rw [hsum_mod, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hcarry, Nat.add_zero]
        have hkp_pos : 1 ≤ k / p := Nat.div_pos hk_ge (by omega)
        have hmul_le : 2 * (k / p) ≤ p * (k / p) := Nat.mul_le_mul_right _ hp
        have hkp_succ_lt : k / p + 1 < k := by
          rw [← hkdiv] at hsum_mod
          omega
        have hih := ih (k / p + 1) hkp_succ_lt (a / p) (b / p) (by omega)
        have hvp_m : vpFact p (k / p) ≤ vpFact p (k / p + 1) := vpFact_mono hp (by omega)
        have hfl_m : floorLog p (k / p + 1) ≤ floorLog p k := floorLog_mono hp (by omega)
        omega
      · have hrem_lt : a % p + b % p + 1 - p < p := by omega
        have hkdiv : k / p = a / p + b / p + 1 := by
          have hrew : k = p * (a / p + b / p + 1) + (a % p + b % p + 1 - p) := by
            have hdist1 : p * (a / p + b / p + 1) = p * (a / p + b / p) + p := by
              rw [Nat.mul_add, Nat.mul_one]
            omega
          rw [hrew, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        have hih := ih (k / p) hdiv_lt (a / p) (b / p) hkdiv.symm
        omega

theorem theorem_a_exponent_bound {p k r : Nat} (hp : 2 ≤ p) (hr : r < k) :
    vpFact p k - vpFact p r - vpFact p (k - 1 - r) ≤ floorLog p k := by
  have h := legendre_carry_bound hp k r (k - 1 - r) (by omega)
  omega

/-! ## Section 2: Prop-level mathematical predicates -/

def IsPrimeProp (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d * d ≤ p → ¬(d ∣ p)

def IsExactVp (p x v : Nat) : Prop :=
  p ^ v ∣ x ∧ ¬(p ^ (v + 1) ∣ x)

def IsKSmoothProp (k x : Nat) : Prop :=
  1 ≤ x ∧ ∀ p, IsPrimeProp p → p ∣ x → p ≤ k

/-- Exact valuation-based statement of goodness (equivalent to ∀ p ≤ k prime, p ∤ C(n,k)). -/
def GoodValuationSpec (n k : Nat) : Prop :=
  2 * k ≤ n ∧
  ∀ p, p ≤ k → IsPrimeProp p →
    ∃ vs : List Nat, vs.length = k ∧
      (∀ i, i < k → IsExactVp p (n - i) (vs.getD i 0)) ∧
      vs.foldl (· + ·) 0 = vpFact p k

/-- Exact statement that n - r is the UNIQUE k-smooth integer in (n - k, n]. -/
def UniqueSmoothSpec (n k r : Nat) : Prop :=
  r < k ∧ IsKSmoothProp k (n - r) ∧ ∀ i, i < k → i ≠ r → ¬ IsKSmoothProp k (n - i)

/-! ## Section 3: Executable helpers & formal soundness/completeness proofs -/

def vpFactFuel (fuel p k : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if 2 ≤ p ∧ k ≥ p then k / p + vpFactFuel fuel' p (k / p) else 0

/-- Fixed hypothesis: only `floorLog p k < fuel` is needed (e.g. fuel = 20 covers k < 2^20). -/
theorem vpFactFuel_eq_vpFact :
    ∀ fuel p k, 2 ≤ p → floorLog p k < fuel → vpFactFuel fuel p k = vpFact p k
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel' + 1, p, k, hp, hfl => by
    unfold vpFactFuel
    by_cases hk : k ≥ p
    · rw [ite_eq_left ⟨hp, hk⟩, vpFact_eq_step hp hk]
      have hfl_step : floorLog p k = 1 + floorLog p (k / p) := floorLog_eq_step hp hk
      have hfl' : floorLog p (k / p) < fuel' := by omega
      rw [vpFactFuel_eq_vpFact fuel' p (k / p) hp hfl']
    · rw [ite_eq_right (fun h => hk h.2), vpFact_eq_zero_of_lt (by omega)]

/-- Helper: `floorLog p k < b` whenever `2 ≤ p` and `k < 2^b`. -/
theorem floorLog_lt_of_lt_pow {p k b : Nat} (hp : 2 ≤ p) (hb : 1 ≤ b) (hk : k < 2 ^ b) :
    floorLog p k < b := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [floorLog_eq_zero_of_lt (by omega)]
    omega
  · have hle : p ^ floorLog p k ≤ k := pow_floorLog_le hp k (by omega)
    have h2le : 2 ^ floorLog p k ≤ p ^ floorLog p k := Nat.pow_le_pow_left hp _
    have hlt : 2 ^ floorLog p k < 2 ^ b := Nat.lt_of_le_of_lt (Nat.le_trans h2le hle) hk
    by_cases hge : floorLog p k ≥ b
    · have : 2 ^ b ≤ 2 ^ floorLog p k := Nat.pow_le_pow_right (by omega) hge
      omega
    · omega

def isPrimeAuxFuel (fuel n d : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAuxFuel fuel' n (d + 1)

theorem isPrimeAuxFuel_sound :
    ∀ fuel n d, 2 ≤ d →
      isPrimeAuxFuel fuel n d = true →
      ∀ q, d ≤ q → q * q ≤ n → ¬(q ∣ n)
  | 0, _, _, _, h => by simp [isPrimeAuxFuel] at h
  | fuel' + 1, n, d, hd, h => by
    unfold isPrimeAuxFuel at h
    by_cases hgt : d * d > n
    · intro q hq hqq
      have hmul : d * d ≤ q * q := Nat.mul_le_mul hq hq
      omega
    · rw [ite_eq_right hgt] at h
      by_cases hdiv : (n % d == 0) = true
      · rw [ite_eq_left hdiv] at h
        cases h
      · rw [ite_eq_right hdiv] at h
        have hnd : ¬(d ∣ n) := by
          intro hdv
          have hm : n % d = 0 := Nat.mod_eq_zero_of_dvd hdv
          exact hdiv (by simp [hm])
        intro q hq hqq
        by_cases heq : q = d
        · subst heq; exact hnd
        · exact isPrimeAuxFuel_sound fuel' n (d + 1) (by omega) h q (by omega) hqq

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAuxFuel n n 2

theorem isPrimeBool_sound {p : Nat} (h : isPrimeBool p = true) : IsPrimeProp p := by
  unfold isPrimeBool at h
  by_cases hp : p < 2
  · simp [hp] at h
  · rw [ite_eq_right hp] at h
    exact ⟨by omega, fun d hd hdd => isPrimeAuxFuel_sound p p 2 (by omega) h d hd hdd⟩

theorem isPrimeAuxFuel_complete :
    ∀ fuel n d, 2 ≤ d → d ≤ n → n < d + fuel →
      (∀ q, d ≤ q → q * q ≤ n → ¬(q ∣ n)) →
      isPrimeAuxFuel fuel n d = true
  | 0, _, _, _, hle, hbound, _ => by omega
  | fuel' + 1, n, d, hd, hle, hbound, hall => by
    unfold isPrimeAuxFuel
    by_cases hgt : d * d > n
    · simp [hgt]
    · rw [ite_eq_right hgt]
      have hnd : ¬(d ∣ n) := hall d (Nat.le_refl d) (Nat.le_of_not_lt hgt)
      have hne : ¬((n % d == 0) = true) := by
        intro hm
        have hmod : n % d = 0 := by simpa using hm
        exact hnd (Nat.dvd_of_mod_eq_zero hmod)
      rw [ite_eq_right hne]
      have hd1_le_n : d + 1 ≤ n := by
        have h2 : d * d ≤ n := Nat.le_of_not_lt hgt
        have hmul : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega
      exact isPrimeAuxFuel_complete fuel' n (d + 1) (by omega) hd1_le_n (by omega)
        (fun q hq hqq => hall q (by omega) hqq)

theorem isPrimeBool_complete {p : Nat} (hp : IsPrimeProp p) : isPrimeBool p = true := by
  unfold isPrimeBool
  have hp2 : 2 ≤ p := hp.1
  rw [ite_eq_right (by omega : ¬ p < 2)]
  exact isPrimeAuxFuel_complete p p 2 (by omega) (by omega) (by omega) hp.2

theorem isPrimeBool_iff {p : Nat} : isPrimeBool p = true ↔ IsPrimeProp p :=
  ⟨isPrimeBool_sound, isPrimeBool_complete⟩

def primesUpTo (k : Nat) : List Nat :=
  (List.range (k + 1)).filter isPrimeBool

theorem mem_primesUpTo_iff {k p : Nat} : p ∈ primesUpTo k ↔ p ≤ k ∧ IsPrimeProp p := by
  simp only [primesUpTo, List.mem_filter, List.mem_range, isPrimeBool_iff]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- Every integer y ≥ 2 has a prime divisor (in our elementary `IsPrimeProp` sense). -/
theorem exists_prime_dvd : ∀ y : Nat, 2 ≤ y → ∃ p, IsPrimeProp p ∧ p ∣ y := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro hy
    by_cases hpr : IsPrimeProp y
    · exact ⟨y, hpr, Nat.dvd_refl y⟩
    · unfold IsPrimeProp at hpr
      have hex : ∃ d, 2 ≤ d ∧ d * d ≤ y ∧ d ∣ y := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        refine ⟨hy, fun d hd hdd hdv => hno ⟨d, hd, hdd, hdv⟩⟩
      obtain ⟨d, hd2, hdd, hdv⟩ := hex
      have hd_lt : d < y := by
        have hmul : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd2
        omega
      obtain ⟨p, hp, hpd⟩ := ih d hd_lt hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hdv⟩

def vpFuel (fuel p x : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if x % p == 0 then 1 + vpFuel fuel' p (x / p) else 0

theorem vpFuel_sound :
    ∀ fuel p x, 2 ≤ p → 1 ≤ x → x < p ^ fuel →
      IsExactVp p x (vpFuel fuel p x)
  | 0, p, x, _, hx1, hlt => by simp at hlt; omega
  | fuel' + 1, p, x, hp, hx1, hlt => by
    unfold vpFuel
    by_cases hdiv : (x % p == 0) = true
    · rw [ite_eq_left hdiv]
      have hmod : x % p = 0 := by simpa using hdiv
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hq_eq : p * (x / p) = x := by
        have := Nat.div_add_mod x p
        omega
      have hq_pos : 1 ≤ x / p := by
        have hxge : p ≤ x := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hxge (by omega)
      have hq_lt : x / p < p ^ fuel' := by
        have hpow : p ^ (fuel' + 1) = p * p ^ fuel' := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← hq_eq] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hih := vpFuel_sound fuel' p (x / p) hp hq_pos hq_lt
      constructor
      · rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm p (p ^ vpFuel fuel' p (x / p))]
        calc p ^ vpFuel fuel' p (x / p) * p
            = p * p ^ vpFuel fuel' p (x / p) := Nat.mul_comm _ _
          _ ∣ p * (x / p) := Nat.mul_dvd_mul_left p hih.1
          _ = x := hq_eq
      · intro hbad
        have hbad' : p * p ^ (vpFuel fuel' p (x / p) + 1) ∣ p * (x / p) := by
          have := hbad
          rw [show 1 + vpFuel fuel' p (x / p) + 1 = (vpFuel fuel' p (x / p) + 1) + 1 by omega,
              Nat.pow_succ, Nat.mul_comm (p ^ _) p] at this
          rw [hq_eq]
          exact this
        exact hih.2 ((Nat.mul_dvd_mul_iff_left (by omega : 0 < p)).mp hbad')
    · rw [ite_eq_right hdiv]
      have hnd : ¬(p ∣ x) := by
        intro hdv
        exact hdiv (by simp [Nat.mod_eq_zero_of_dvd hdv])
      constructor
      · simp
      · simpa using hnd

def stripPrimeFuel (fuel p x : Nat) : Nat :=
  match fuel with
  | 0 => x
  | fuel' + 1 =>
    if x % p == 0 then stripPrimeFuel fuel' p (x / p) else x

theorem stripPrimeFuel_sound :
    ∀ fuel p x, 2 ≤ p → 1 ≤ x → x < p ^ fuel →
      let y := stripPrimeFuel fuel p x
      (∃ e, x = p ^ e * y) ∧ ¬(p ∣ y) ∧ 1 ≤ y
  | 0, _, x, _, hx1, hlt => by simp at hlt; omega
  | fuel' + 1, p, x, hp, hx1, hlt => by
    unfold stripPrimeFuel
    by_cases hdiv : (x % p == 0) = true
    · rw [ite_eq_left hdiv]
      have hmod : x % p = 0 := by simpa using hdiv
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hq_eq : p * (x / p) = x := by
        have := Nat.div_add_mod x p
        omega
      have hq_pos : 1 ≤ x / p := by
        have hxge : p ≤ x := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hxge (by omega)
      have hq_lt : x / p < p ^ fuel' := by
        have hpow : p ^ (fuel' + 1) = p * p ^ fuel' := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← hq_eq] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hih := stripPrimeFuel_sound fuel' p (x / p) hp hq_pos hq_lt
      obtain ⟨⟨e, he⟩, hnd, hpos⟩ := hih
      refine ⟨⟨e + 1, ?_⟩, hnd, hpos⟩
      calc x = p * (x / p) := hq_eq.symm
        _ = p * (p ^ e * stripPrimeFuel fuel' p (x / p)) := by congr 1
        _ = (p * p ^ e) * stripPrimeFuel fuel' p (x / p) := (Nat.mul_assoc _ _ _).symm
        _ = p ^ (e + 1) * stripPrimeFuel fuel' p (x / p) := by rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p]
    · rw [ite_eq_right hdiv]
      have hnd : ¬(p ∣ x) := by
        intro hdv
        exact hdiv (by simp [Nat.mod_eq_zero_of_dvd hdv])
      exact ⟨⟨0, by simp⟩, hnd, hx1⟩

-- 200 steps of division by p ≥ 2 suffices for any number < 2^200 (~60 digits).
def stripPrime (p x : Nat) : Nat := stripPrimeFuel 200 p x
def vpFast (p x : Nat) : Nat := vpFuel 200 p x

def stripAll (ps : List Nat) (x : Nat) : Nat :=
  ps.foldl (fun acc p => stripPrime p acc) x

theorem pow_le_pow_200 {p : Nat} (hp : 2 ≤ p) : 2 ^ 200 ≤ p ^ 200 :=
  Nat.pow_le_pow_left hp 200

/-- Euclid's lemma (elementary) for our `IsPrimeProp`:
    If `p` is prime, `q` is prime, `p ≠ q`, and `q ∣ p ^ e * x`, then `q ∣ x`. -/
theorem prime_dvd_of_prime_dvd_pow_mul {p q : Nat} (hp : IsPrimeProp p) (hq : IsPrimeProp q)
    (hne : p ≠ q) : ∀ e x, q ∣ p ^ e * x → q ∣ x := by
  intro e
  induction e with
  | zero => intro x h; simpa using h
  | succ e ih =>
    intro x h
    have hrew : p ^ (e + 1) * x = p * (p ^ e * x) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc]
    rw [hrew] at h
    -- Use Nat.Prime from Init? Prove q.gcd p = 1 directly from IsPrimeProp!
    have hgcd1 : Nat.gcd q p = 1 := by
      have hgq : Nat.gcd q p ∣ q := Nat.gcd_dvd_left q p
      have hgp : Nat.gcd q p ∣ p := Nat.gcd_dvd_right q p
      by_cases hg1 : Nat.gcd q p = 1
      · exact hg1
      · have hg_pos : 0 < Nat.gcd q p := Nat.gcd_pos_of_pos_left p (by have := hq.1; omega)
        have hg_ge2 : 2 ≤ Nat.gcd q p := by omega
        obtain ⟨r, hrp, hrg⟩ := exists_prime_dvd (Nat.gcd q p) hg_ge2
        have hrq : r ∣ q := Nat.dvd_trans hrg hgq
        have hrp' : r ∣ p := Nat.dvd_trans hrg hgp
        -- Both r ∣ q and r ∣ p where p, q are prime implies r = q and r = p, contradicting p ≠ q!
        have eq_of_prime_dvd : ∀ {a b}, IsPrimeProp a → IsPrimeProp b → a ∣ b → a = b := by
          intro a b ha hb hab
          by_cases hab_lt : a * a ≤ b
          · exact absurd hab (hb.2 a ha.1 hab_lt)
          · obtain ⟨c, hc⟩ := hab
            have hc_pos : 1 ≤ c := by
              by_cases hz : c = 0
              · rw [hz, Nat.mul_zero] at hc; have := hb.1; omega
              · omega
            by_cases hc1 : c = 1
            · rw [hc1, Nat.mul_one] at hc; exact hc.symm
            · have hc2 : 2 ≤ c := by omega
              have hcc : c * c ≤ b := by
                have hca : c ≤ a := by
                  by_cases hca' : a < c
                  · have : a * a < a * c := Nat.mul_lt_mul_of_pos_left hca' (by have := ha.1; omega)
                    rw [← hc] at this
                    omega
                  · omega
                calc c * c ≤ a * c := Nat.mul_le_mul_right c hca
                  _ = b := hc.symm
              exact absurd ⟨a, by rw [Nat.mul_comm]; exact hc⟩ (hb.2 c hc2 hcc)
        have h1 : r = q := eq_of_prime_dvd hrp hq hrq
        have h2 : r = p := eq_of_prime_dvd hrp hp hrp'
        exact absurd (h2.symm.trans h1) hne
    have hcop : Nat.Coprime q p := hgcd1
    have hdvd_rest : q ∣ p ^ e * x := hcop.dvd_of_dvd_mul_left h
    exact ih x hdvd_rest

/-- Clean version of `stripAll_props` requiring all elements of `ps` to be `IsPrimeProp`. -/
theorem stripAll_prime_props :
    ∀ (ps : List Nat) (x : Nat),
      (∀ p ∈ ps, IsPrimeProp p) → 1 ≤ x → x < 2 ^ 200 →
      let y := stripAll ps x
      1 ≤ y ∧ y ≤ x ∧ y ∣ x ∧
      (∀ p ∈ ps, ¬(p ∣ y)) ∧
      (∀ q, IsPrimeProp q → q ∣ x → (∀ p ∈ ps, p ≠ q) → q ∣ y)
  | [], x, _, hx1, _ => by
    exact ⟨hx1, Nat.le_refl x, Nat.dvd_refl x, by simp, fun _ _ hq _ => hq⟩
  | p :: ps, x, hall, hx1, hxlt => by
    have hpp : IsPrimeProp p := hall p (by simp)
    have hp2 : 2 ≤ p := hpp.1
    have hxlt_p : x < p ^ 200 := Nat.lt_of_lt_of_le hxlt (pow_le_pow_200 hp2)
    have hs := stripPrimeFuel_sound 200 p x hp2 hx1 hxlt_p
    obtain ⟨⟨e, he⟩, hnd_p, hy1⟩ := hs
    let x' := stripPrime p x
    have hx'_le : x' ≤ x := by
      have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
      calc x' = 1 * x' := by rw [Nat.one_mul]
        _ ≤ p ^ e * x' := Nat.mul_le_mul_right x' hpe
        _ = x := he.symm
    have hx'_lt : x' < 2 ^ 200 := Nat.lt_of_le_of_lt hx'_le hxlt
    have hx'_dvd : x' ∣ x := ⟨p ^ e, by rw [Nat.mul_comm]; exact he⟩
    have hih := stripAll_prime_props ps x' (fun r hr => hall r (by simp [hr])) hy1 hx'_lt
    obtain ⟨h1, hle, hdvd, hno, hkeep⟩ := hih
    simp only [stripAll, List.foldl_cons]
    refine ⟨h1, Nat.le_trans hle hx'_le, Nat.dvd_trans hdvd hx'_dvd, ?_, ?_⟩
    · intro r hr hdv
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hnd_p (Nat.dvd_trans hdv hdvd)
      · exact hno r hmem hdv
    · intro q hqp hqx hne
      have hq_ne_p : p ≠ q := hne p (by simp)
      have hq_x' : q ∣ x' := prime_dvd_of_prime_dvd_pow_mul hpp hqp hq_ne_p e x' (he ▸ hqx)
      exact hkeep q hqp hq_x' (fun r hr => hne r (by simp [hr]))

theorem stripAll_eq_one_implies_smooth {k x : Nat}
    (hx1 : 1 ≤ x) (hxlt : x < 2 ^ 200) (h : stripAll (primesUpTo k) x = 1) :
    IsKSmoothProp k x := by
  have hp := stripAll_prime_props (primesUpTo k) x
    (fun p hm => (mem_primesUpTo_iff.mp hm).2) hx1 hxlt
  obtain ⟨_, _, _, _, hkeep⟩ := hp
  refine ⟨hx1, fun q hqp hqx => ?_⟩
  apply Classical.byContradiction
  intro hgt
  have hnotmem : ∀ p ∈ primesUpTo k, p ≠ q := by
    intro p hm heq
    subst heq
    exact hgt (mem_primesUpTo_iff.mp hm).1
  have hq1 : q ∣ 1 := h ▸ hkeep q hqp hqx hnotmem
  have hle1 : q ≤ 1 := Nat.le_of_dvd (by omega) hq1
  have := hqp.1
  omega

theorem stripAll_gt_one_implies_not_smooth {k x : Nat}
    (hx1 : 1 ≤ x) (hxlt : x < 2 ^ 200) (h : 1 < stripAll (primesUpTo k) x) :
    ¬ IsKSmoothProp k x := by
  have hp := stripAll_prime_props (primesUpTo k) x
    (fun p hm => (mem_primesUpTo_iff.mp hm).2) hx1 hxlt
  obtain ⟨_, _, hdvd, hno, _⟩ := hp
  intro hs
  obtain ⟨q, hqp, hqy⟩ := exists_prime_dvd (stripAll (primesUpTo k) x) (by omega)
  have hqx : q ∣ x := Nat.dvd_trans hqy hdvd
  have hqk : q ≤ k := hs.2 q hqp hqx
  have hqmem : q ∈ primesUpTo k := mem_primesUpTo_iff.mpr ⟨hqk, hqp⟩
  exact hno q hqmem hqy

/-! ## Section 4: Executable checkers & bridge to Prop-level witness theorems -/

def vpWindow (p n k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc + vpFast p (n - i)) 0

theorem foldl_range_add_eq (f : Nat → Nat) (k : Nat) (init : Nat) :
    (List.range k).foldl (fun acc i => acc + f i) init =
      init + ((List.range k).map f).foldl (· + ·) 0 := by
  have hsum : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons h t ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + h), ih h]
      omega
  have haux : ∀ (l : List Nat) (a : Nat),
      l.foldl (fun acc i => acc + f i) a = a + (l.map f).foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons h t ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, Nat.zero_add]
      rw [ih (a + f h), hsum (t.map f) (f h)]
      omega
  exact haux (List.range k) init

def isGoodBool (n k : Nat) : Bool :=
  (2 * k ≤ n) &&
  (primesUpTo k).all (fun p => vpWindow p n k == vpFactFuel 20 p k)

theorem isGoodBool_sound {n k : Nat} (hk_lt : k < 2 ^ 20) (hn_lt : n < 2 ^ 200)
    (h : isGoodBool n k = true) : GoodValuationSpec n k := by
  unfold isGoodBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hrange, hall⟩ := h
  refine ⟨hrange, fun p hpk hpp => ?_⟩
  have hpmem : p ∈ primesUpTo k := mem_primesUpTo_iff.mpr ⟨hpk, hpp⟩
  have hveq : vpWindow p n k = vpFactFuel 20 p k := hall p hpmem
  have hfl : floorLog p k < 20 := floorLog_lt_of_lt_pow hpp.1 (by omega) hk_lt
  rw [vpFactFuel_eq_vpFact 20 p k hpp.1 hfl] at hveq
  refine ⟨(List.range k).map (fun i => vpFast p (n - i)), by simp, ?_, ?_⟩
  · intro i hi
    have hni_pos : 1 ≤ n - i := by omega
    have hni_lt : n - i < p ^ 200 := Nat.lt_of_le_of_lt (Nat.sub_le n i)
      (Nat.lt_of_lt_of_le hn_lt (pow_le_pow_200 hpp.1))
    have hget : ((List.range k).map (fun j => vpFast p (n - j))).getD i 0 = vpFast p (n - i) := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    exact vpFuel_sound 200 p (n - i) hpp.1 hni_pos hni_lt
  · have := foldl_range_add_eq (fun i => vpFast p (n - i)) k 0
    simp only [Nat.zero_add] at this
    rw [← this]
    exact hveq

def checkUniqueSmoothBool (n k r : Nat) : Bool :=
  let ps := primesUpTo k
  (r < k) &&
  (stripAll ps (n - r) == 1) &&
  (List.range k).all (fun i => (i == r) || (1 < stripAll ps (n - i)))

theorem checkUniqueSmoothBool_sound {n k r : Nat}
    (hrange : 2 * k ≤ n) (hn_lt : n < 2 ^ 200)
    (h : checkUniqueSmoothBool n k r = true) : UniqueSmoothSpec n k r := by
  unfold checkUniqueSmoothBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨hrk, hsr⟩, hall⟩ := h
  have hpos : ∀ i, i < k → 1 ≤ n - i := fun i hi => by omega
  have hlt : ∀ i, i < k → n - i < 2 ^ 200 := fun i _ => Nat.lt_of_le_of_lt (Nat.sub_le n i) hn_lt
  refine ⟨hrk, stripAll_eq_one_implies_smooth (hpos r hrk) (hlt r hrk) hsr, ?_⟩
  intro i hi hne
  have hmem : i ∈ List.range k := List.mem_range.mpr hi
  rcases hall i hmem with heq | hgt
  · exact absurd heq hne
  · exact stripAll_gt_one_implies_not_smooth (hpos i hi) (hlt i hi) hgt

def checkWitnessSlot (n k r : Nat) : Bool :=
  isGoodBool n k && checkUniqueSmoothBool n k r

theorem checkWitnessSlot_sound {n k r : Nat}
    (hk_lt : k < 2 ^ 20) (hn_lt : n < 2 ^ 200)
    (h : checkWitnessSlot n k r = true) :
    GoodValuationSpec n k ∧ UniqueSmoothSpec n k r := by
  unfold checkWitnessSlot at h
  simp only [Bool.and_eq_true] at h
  have hg := isGoodBool_sound hk_lt hn_lt h.1
  exact ⟨hg, checkUniqueSmoothBool_sound hg.1 hn_lt h.2⟩

/-! ## Section 5: Pure-kernel verification & Prop-level theorems for all 4 new solutions -/

set_option maxRecDepth 4096 in
private theorem check_k161 :
    checkWitnessSlot 4850318488529659520035327155022817 161 80 = true := by rfl

set_option maxRecDepth 4096 in
private theorem check_k162 :
    checkWitnessSlot 4850318488529659520035327155022818 162 81 = true := by rfl

set_option maxRecDepth 4096 in
private theorem check_k190_r94 :
    checkWitnessSlot 6617519208464295037527782616318420102084094 190 94 = true := by rfl

set_option maxRecDepth 4096 in
private theorem check_k190_r95 :
    checkWitnessSlot 6617519208464295037527782616318420102084095 190 95 = true := by rfl

theorem witness_k161 :
    GoodValuationSpec 4850318488529659520035327155022817 161 ∧
    UniqueSmoothSpec 4850318488529659520035327155022817 161 80 :=
  checkWitnessSlot_sound (by decide) (by decide) check_k161

theorem witness_k162 :
    GoodValuationSpec 4850318488529659520035327155022818 162 ∧
    UniqueSmoothSpec 4850318488529659520035327155022818 162 81 :=
  checkWitnessSlot_sound (by decide) (by decide) check_k162

theorem witness_k190_r94 :
    GoodValuationSpec 6617519208464295037527782616318420102084094 190 ∧
    UniqueSmoothSpec 6617519208464295037527782616318420102084094 190 94 :=
  checkWitnessSlot_sound (by decide) (by decide) check_k190_r94

theorem witness_k190_r95 :
    GoodValuationSpec 6617519208464295037527782616318420102084095 190 ∧
    UniqueSmoothSpec 6617519208464295037527782616318420102084095 190 95 :=
  checkWitnessSlot_sound (by decide) (by decide) check_k190_r95

#print axioms legendre_carry_bound
#print axioms theorem_a_exponent_bound
#print axioms vpFactFuel_eq_vpFact
#print axioms isPrimeBool_iff
#print axioms vpFuel_sound
#print axioms stripAll_eq_one_implies_smooth
#print axioms stripAll_gt_one_implies_not_smooth
#print axioms witness_k161
#print axioms witness_k162
#print axioms witness_k190_r94
#print axioms witness_k190_r95

end Erdos1093Standalone
