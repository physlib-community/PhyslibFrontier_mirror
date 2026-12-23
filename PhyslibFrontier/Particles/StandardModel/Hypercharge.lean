/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.ColorWeakRepresentation
/-!

# The hypercharges of one generation of fermions

## i. Overview

The `15` left-handed Weyl fermions of one generation, numbered as in
`StandardModel.colorWeakRepresentation`, have hypercharge `1/6` in the quark doublet `Q`, `-2/3`
in the up antiquark `u^c`, `1/3` in the down antiquark `d^c`, `-1/2` in the lepton doublet `L` and
`1` for the positron `e^c`.

The hypercharge `Y` is normalized so that the electric charge is `T₃ + Y`, where `T₃` is the
third component of weak isospin. Baez and Huerta use a hypercharge twice this one. Physlib's
fermion multiplets, such as `StandardModel.DownSinglet`, use six times this one, for the
right-handed fields rather than their conjugates.

The hypercharges sum to zero, `6 · 1/6 - 3 · 2/3 + 3 · 1/3 - 2 · 1/2 + 1 = 0`. Each multiplet has a
single hypercharge, so the hypercharge matrix commutes with every color and weak matrix.

## ii. Key results

- `StandardModel.hypercharge` : the hypercharges of the fermions of one generation.
- `StandardModel.hypercharge_last` : the positron `e^c` has hypercharge `1`.
- `StandardModel.sum_hypercharge_eq_zero` : they sum to zero.
- `StandardModel.commute_diagonal_hypercharge_representationMatrix_colorWeakRepresentation` : the
  hypercharge matrix commutes with the color and weak action.

## iii. Table of contents

- A. The hypercharges

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4, Table 1 (the
  representations of the fermions of one generation),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]

-/

@[expose] public section

namespace StandardModel

open FermionRepresentation

/-!

## A. The hypercharges

-/

/-- The hypercharges of the `15` fermions of one generation, in the order `Q`, `u^c`, `d^c`, `L`,
  `e^c`: six of `1/6`, three of `-2/3`, three of `1/3`, two of `-1/2` and one of `1`. -/
noncomputable def hypercharge : Fin 15 → ℝ :=
  ![1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, -2 / 3, -2 / 3, -2 / 3, 1 / 3, 1 / 3, 1 / 3,
    -1 / 2, -1 / 2, 1]

/-- The positron `e^c`, the last fermion of the generation, has hypercharge `1`. -/
@[simp]
lemma hypercharge_last : hypercharge (Fin.last 14) = 1 := rfl

/-- The hypercharges of one generation, given multiplet by multiplet. -/
lemma hypercharge_eq_append : hypercharge =
    Fin.append (fun _ : Fin (3 * 2) => 1 / 6) (Fin.append (fun _ : Fin (3 * 1) => -2 / 3)
      (Fin.append (fun _ : Fin (3 * 1) => 1 / 3) (Fin.append (fun _ : Fin (1 * 2) => -1 / 2)
        (fun _ : Fin 1 => 1)))) := by
  funext i
  fin_cases i <;> rfl

/-- The hypercharges of one generation sum to zero, so hypercharge has no mixed gravitational
  anomaly. -/
lemma sum_hypercharge_eq_zero : ∑ i, hypercharge i = 0 := by
  simp [hypercharge, Fin.sum_univ_succ]
  norm_num

/-- The hypercharge matrix commutes with every color and weak generator, since each multiplet of
  one generation has a single hypercharge. -/
lemma commute_diagonal_hypercharge_representationMatrix_colorWeakRepresentation
    (x : SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ) :
    Commute (Matrix.diagonal fun i => (hypercharge i : ℂ))
      (colorWeakRepresentation.representationMatrix x) := by
  have hconst {k : ℕ} (c : ℝ) (M : Matrix (Fin k) (Fin k) ℂ) :
      Commute (Matrix.diagonal fun _ => (c : ℂ)) M := by
    rw [← Matrix.smul_one_eq_diagonal]
    exact (Commute.one_left M).smul_left _
  rw [hypercharge_eq_append, colorWeakRepresentation]
  refine commute_diagonal_append_representationMatrix_directSum (n := 3 * 2)
    (m := 3 * 1 + (3 * 1 + (1 * 2 + 1))) _ _ (hconst _ _) ?_
  refine commute_diagonal_append_representationMatrix_directSum (n := 3 * 1)
    (m := 3 * 1 + (1 * 2 + 1)) _ _ (hconst _ _) ?_
  refine commute_diagonal_append_representationMatrix_directSum (n := 3 * 1) (m := 1 * 2 + 1)
    _ _ (hconst _ _) ?_
  exact commute_diagonal_append_representationMatrix_directSum (n := 1 * 2) (m := 1) _ _
    (hconst _ _) (hconst _ _)

end StandardModel
