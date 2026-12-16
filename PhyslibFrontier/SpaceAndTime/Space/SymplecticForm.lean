/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Module
/-!

# The standard symplectic form on `ℝⁿ × ℝⁿ`

## i. Overview

The canonical commutation relations of a particle in `n` dimensions,
`[Q_j, P_k] = i δ_jk`, `[Q_j, Q_k] = 0`, `[P_j, P_k] = 0`, are summarised by one antisymmetric
bilinear form on the phase space `ℝ²ⁿ = ℝⁿ × ℝⁿ`, the standard symplectic form
`Π((q, p), (q', p')) = q·p' - p·q'`. For the field operators `A_S(q, p) = q·Q + p·P` they read
`[A_S(x), A_S(y)] = iΠ(x, y)`, and for the Weyl operators
`W_S(x) W_S(y) = e^{-iΠ(x, y)/2} W_S(x + y)`. The first is
`QuantumMechanics.schrodingerRepresentationFieldCLM_commutation`; the second is
`QuantumMechanics.weylOperator_mul_weylOperator`.

We write the phase space as `Space n × Space n`, with elements `x = (q, p)`. Here `q` is the
coefficient of the position operators `Q` and `p` that of the momentum operators `P`.

## ii. Key results

- `Space.symplecticForm` : the symplectic form `Π` on `ℝ²ⁿ = Space n × Space n`.
- `Space.symplecticForm_isAlt` : `Π(x, x) = 0`.
- `Space.symplecticForm_nondegenerate` : only `x = 0` satisfies `Π(x, y) = 0` for every `y`.

## iii. Table of contents

- A. The symplectic form

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Chapter 14. [ref: hall2013quantum]

-/

@[expose] public section

namespace Space

noncomputable section

open scoped InnerProductSpace

/-!

## A. The symplectic form

-/

/-- The standard symplectic form on the phase space `ℝ²ⁿ = ℝⁿ × ℝⁿ`,
`Π((q, p), (q', p')) = q·p' - p·q'`. -/
def symplecticForm (n : ℕ) : LinearMap.BilinForm ℝ (Space n × Space n) :=
  (innerₗ (Space n)).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.snd ℝ _ _) -
    (innerₗ (Space n)).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

@[simp]
lemma symplecticForm_apply {n : ℕ} (x y : Space n × Space n) :
    symplecticForm n x y = ⟪x.1, y.2⟫_ℝ - ⟪x.2, y.1⟫_ℝ := rfl

/-- The symplectic form is antisymmetric: `Π(x, x) = 0` for every phase-space vector. -/
lemma symplecticForm_isAlt (n : ℕ) : (symplecticForm n).IsAlt := fun x => by
  simp [real_inner_comm]

/-- The symplectic form `Π` is nondegenerate: only `x = 0` satisfies `Π(x, y) = 0` for every
phase-space vector `y`. So every nonzero combination of positions and momenta fails to commute with
some other combination. -/
lemma symplecticForm_nondegenerate (n : ℕ) : (symplecticForm n).Nondegenerate := by
  refine ⟨fun x h => Prod.ext ?_ ?_, fun x h => Prod.ext ?_ ?_⟩
  · simpa using h (0, x.1)
  · simpa using h (x.2, 0)
  · simpa using h (0, x.1)
  · simpa using h (x.2, 0)

end

end Space
