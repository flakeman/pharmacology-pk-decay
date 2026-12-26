import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Pharmacology

/-- One-compartment pharmacokinetic elimination parameters over `ℝ`. -/
structure PKParams where
  k : ℝ          -- elimination fraction per step in (0, 1)
  cMax : ℝ       -- upper toxic threshold > 0
  hk_pos : 0 < k
  hk_lt : k < 1
  hcMax : 0 < cMax

/-- Single elimination step: `C' = (1 - k) * C`. -/
def step (p : PKParams) (c : ℝ) : ℝ := (1 - p.k) * c

/-- End-to-end safety theorem: any concentration `0 < C ≤ C_max` stays non-negative,
strictly decays, and remains below the toxic threshold `C_max`. -/
theorem pk_decay_and_safety_e2e (p : PKParams) (c : ℝ)
    (hpos : 0 < c) (hsafe : c ≤ p.cMax) :
    0 < step p c ∧ step p c < c ∧ step p c < p.cMax := by
  have h1 : 0 < 1 - p.k := by linarith [p.hk_lt]
  have hstep_pos : 0 < step p c := mul_pos h1 hpos
  have hstep_lt : step p c < c := by
    dsimp only [step]
    nlinarith [p.hk_pos, hpos]
  exact ⟨hstep_pos, hstep_lt, lt_of_lt_of_le hstep_lt hsafe⟩

#print axioms pk_decay_and_safety_e2e

end Pharmacology
