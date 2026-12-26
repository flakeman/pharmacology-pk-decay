# One-Compartment PK Decay and Safety Bound in Lean 4 (`Mathlib4`)

Machine-checked formalization over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Medical Sciences / Pharmacology

## Verification
- `lake env lean PharmacologyModel.lean` → **exit code `0`** (0 errors, 0 `sorry`, 0 `admit`).
- `#print axioms pk_decay_and_safety_e2e` → `[propext, Classical.choice, Quot.sound]`.
