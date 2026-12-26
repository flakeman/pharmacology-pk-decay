# One-Compartment Pharmacokinetics (PK) Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655636.svg)](https://doi.org/10.5281/zenodo.25655636)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **one-compartment discrete-time pharmacokinetics** (`leanprover/lean4:v4.38.0-rc2`), including closed-form geometric decay, infinite-horizon toxicity safety, safe bolus dosing, and a formal overdose counterexample.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Medical Sciences / `Pharmacology`

## Library Overview (`PharmacologyLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `PKParams`, `DrugState`, `DoseEvent`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `decay_factor_pos` — `0 < 1 - k`.
2. `step_pos` — positive concentration stays strictly positive.
3. `step_strict_decay` — `step p c < c` for `c > 0`.
4. `step_below_cMax` — remains strictly below toxic ceiling.
5. `iter_closed_form` — exact geometric decay `iterate p c₀ n = (1 - k)^n * c₀`.
6. `iter_pos` — remains strictly positive for all `n : ℕ`.
7. `iter_safe` — infinite-horizon safety `0 ≤ iterate p c₀ n ≤ cMax`.
8. `dose_step_safe` — bounded bolus dosing preserves `[0, cMax]`.
9. `overdose_counterexample` — formal proof that an excessive bolus breaches `cMax`.
10. **`pk_decay_and_safety_e2e`** — end-to-end safety, decay, and closed-form theorem.

### Verification Status
- `lake env lean PharmacologyLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Quick Start
```bash
git clone https://github.com/flakeman/pharmacology-pk-decay.git
cd pharmacology-pk-decay
lake env lean PharmacologyLibrary.lean
```

## Citation
```bibtex
@software{kulanov2026_pharmacology_pk_decay,
  author = {Kulanov, Vladimir},
  title = {One-Compartment Pharmacokinetics (PK) Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655636},
  url = {https://github.com/flakeman/pharmacology-pk-decay}
}
```
