import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# One-Compartment Pharmacokinetics (PK) Library

An idiomatic Lean 4 / Mathlib4 formalization of **one-compartment discrete-time
pharmacokinetics** over `ℝ`, including closed-form exponential/geometric decay,
infinite-horizon safety below the toxic ceiling, dosing events, and an overdose
counterexample.

## Main Definitions
* `PKParams`: Elimination fraction `k ∈ (0, 1)`, minimum effective level `cMin ≥ 0`,
  and toxic ceiling `cMax > 0`.
* `DrugState`: Valid concentration certificate `c ∈ [0, cMax]`.
* `DoseEvent`: Bolus dose increment `d ≥ 0`.
* `step`, `iterate`, `applyDose`, `inWindow`.

## Main Results
* `decay_factor_pos`: `0 < 1 - k`.
* `step_pos` / `step_strict_decay` / `step_below_cMax`: Single-step PK properties.
* `iter_closed_form`: Exact geometric decay `iterate p c₀ n = (1 - k)^n * c₀`.
* `iter_pos` / `iter_safe`: Infinite-horizon positivity and toxicity safety.
* `dose_step_safe`: Safe dosing preserves `[0, cMax]`.
* `overdose_counterexample`: Formal proof that an excessive bolus breaches `cMax`.
* `pk_decay_and_safety_e2e`: End-to-end safety and decay theorem.
-/

namespace Pharmacology

/-- One-compartment pharmacokinetic elimination parameters over `ℝ`. -/
structure PKParams where
  /-- Fraction of drug eliminated per step (`0 < k < 1`). -/
  k : ℝ
  /-- Minimum effective therapeutic concentration (`0 ≤ cMin`). -/
  cMin : ℝ
  /-- Upper toxic concentration threshold (`cMax > 0`). -/
  cMax : ℝ
  hk_pos : 0 < k
  hk_lt : k < 1
  hcMin : 0 ≤ cMin
  hcMax : 0 < cMax

/-- Valid drug concentration state `c ∈ [0, cMax]`. -/
structure DrugState (p : PKParams) where
  c : ℝ
  hlo : 0 ≤ c
  hhi : c ≤ p.cMax

/-- Bolus dosing event adding non-negative concentration `d`. -/
structure DoseEvent where
  d : ℝ
  hd : 0 ≤ d

/-- Single elimination step: `C' = (1 - k) * C`. -/
def step (p : PKParams) (c : ℝ) : ℝ := (1 - p.k) * c

/-- `n`-step elimination trajectory without dosing. -/
def iterate (p : PKParams) (c0 : ℝ) : ℕ → ℝ
  | 0 => c0
  | n + 1 => step p (iterate p c0 n)

/-- Apply a bolus dose followed by one elimination step. -/
def applyDose (p : PKParams) (c d : ℝ) : ℝ := step p (c + d)

/-- Therapeutic window predicate `cMin ≤ c ≤ cMax`. -/
def inWindow (p : PKParams) (c : ℝ) : Prop := p.cMin ≤ c ∧ c ≤ p.cMax

/-! ### Single-Step Properties -/

/-- The retention factor `1 - k` is strictly positive. -/
lemma decay_factor_pos (p : PKParams) : 0 < 1 - p.k := by
  linarith [p.hk_lt]

/-- Positive concentration remains strictly positive after one step. -/
theorem step_pos (p : PKParams) (c : ℝ) (hc : 0 < c) : 0 < step p c :=
  mul_pos (decay_factor_pos p) hc

/-- Positive concentration strictly decreases after one elimination step. -/
theorem step_strict_decay (p : PKParams) (c : ℝ) (hc : 0 < c) : step p c < c := by
  dsimp only [step]
  nlinarith [p.hk_pos, hc]

/-- A concentration within `(0, cMax]` remains strictly below `cMax`. -/
theorem step_below_cMax (p : PKParams) (c : ℝ) (hpos : 0 < c) (hsafe : c ≤ p.cMax) :
    step p c < p.cMax :=
  lt_of_lt_of_le (step_strict_decay p c hpos) hsafe

/-! ### Infinite-Horizon Decay & Dosing -/

/-- **Closed-form geometric decay**: `iterate p c₀ n = (1 - k)^n * c₀`. -/
theorem iter_closed_form (p : PKParams) (c0 : ℝ) :
    ∀ n : ℕ, iterate p c0 n = (1 - p.k) ^ n * c0
  | 0 => by simp [iterate]
  | n + 1 => by
      simp only [iterate, step, iter_closed_form p c0 n]
      ring

/-- Positive initial concentration stays strictly positive for all `n : ℕ`. -/
theorem iter_pos (p : PKParams) (c0 : ℝ) (hc0 : 0 < c0) (n : ℕ) :
    0 < iterate p c0 n := by
  rw [iter_closed_form]
  exact mul_pos (pow_pos (decay_factor_pos p) n) hc0

/-- Starting from `c₀ ∈ [0, cMax]`, concentration stays below `cMax` for all `n : ℕ`. -/
theorem iter_safe (p : PKParams) (c0 : ℝ) (hlo : 0 ≤ c0) (hhi : c0 ≤ p.cMax) :
    ∀ n : ℕ, 0 ≤ iterate p c0 n ∧ iterate p c0 n ≤ p.cMax
  | 0 => ⟨hlo, hhi⟩
  | n + 1 => by
      have ⟨hn_lo, hn_hi⟩ := iter_safe p c0 hlo hhi n
      refine ⟨mul_nonneg (le_of_lt (decay_factor_pos p)) hn_lo, ?_⟩
      dsimp only [iterate, step]
      nlinarith [p.hk_pos, hn_lo, hn_hi]

/-- Safe bolus dosing preserves `[0, cMax]` after elimination. -/
theorem dose_step_safe (p : PKParams) (c : ℝ) (e : DoseEvent)
    (hc : 0 ≤ c) (hbound : c + e.d ≤ p.cMax) :
    0 ≤ applyDose p c e.d ∧ applyDose p c e.d ≤ p.cMax := by
  have hsum_nn : 0 ≤ c + e.d := add_nonneg hc e.hd
  refine ⟨mul_nonneg (le_of_lt (decay_factor_pos p)) hsum_nn, ?_⟩
  dsimp only [applyDose, step]
  nlinarith [p.hk_pos, hsum_nn, hbound]

/-- **Formal overdose counterexample**: an excessive bolus breaches the toxic ceiling `cMax`. -/
theorem overdose_counterexample (p : PKParams) :
    ∃ d : ℝ, 0 < d ∧ p.cMax < applyDose p 0 d := by
  let d := 2 * p.cMax / (1 - p.k)
  have hf : 0 < 1 - p.k := decay_factor_pos p
  refine ⟨d, div_pos (by linarith [p.hcMax]) hf, ?_⟩
  dsimp only [applyDose, step, d]
  have hcalc : (1 - p.k) * (0 + 2 * p.cMax / (1 - p.k)) = 2 * p.cMax := by
    field_simp [ne_of_gt hf]
    ring
  rw [hcalc]
  linarith [p.hcMax]

/-! ### End-to-End Theorem -/

/-- **End-to-end pharmacokinetics theorem**:
for any `0 < c ≤ cMax`, elimination preserves positivity, strictly decays concentration,
keeps it strictly below `cMax`, and matches the closed-form geometric law for all `n : ℕ`. -/
theorem pk_decay_and_safety_e2e (p : PKParams) (c : ℝ)
    (hpos : 0 < c) (hsafe : c ≤ p.cMax) :
    0 < step p c ∧
    step p c < c ∧
    step p c < p.cMax ∧
    (∀ n : ℕ, iterate p c n = (1 - p.k) ^ n * c) :=
  ⟨step_pos p c hpos,
   step_strict_decay p c hpos,
   step_below_cMax p c hpos hsafe,
   iter_closed_form p c⟩

#print axioms pk_decay_and_safety_e2e
#print axioms iter_safe
#print axioms dose_step_safe
#print axioms overdose_counterexample

end Pharmacology
