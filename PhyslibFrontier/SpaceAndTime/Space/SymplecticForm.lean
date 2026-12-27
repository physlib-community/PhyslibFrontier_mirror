/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Module
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.SymplecticBasis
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

A phase space may also be given without preferred positions and momenta, as a finite-dimensional
real vector space with a symplectic form `ω`. One can then always choose canonical coordinates
`(q, p)`, in which `ω` becomes the standard form `Π`. So there is no loss in working on `ℝⁿ × ℝⁿ`.

## ii. Key results

- `Space.symplecticForm` : the symplectic form `Π` on `ℝ²ⁿ = Space n × Space n`.
- `Space.symplecticForm_isAlt` : `Π(x, x) = 0`.
- `Space.symplecticForm_nondegenerate` : only `x = 0` satisfies `Π(x, y) = 0` for every `y`.
- `Space.exists_linearEquiv_symplecticForm_eq` : every finite-dimensional symplectic vector space
  has canonical coordinates.

## iii. Table of contents

- A. The symplectic form
- B. Canonical coordinates

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations).
  [ref: hall2013quantum]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the symplectic form `(η₁, q₁) ω (η₂, q₂) = η₁ q₂ - η₂ q₁`, and the
  identification of every finite-dimensional symplectic space with a space carrying this form).
  Dereziński's `(η, q)` are the `(q, p)` of this file.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS2>. [ref: derezinski2006]
* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., section 41 (the symplectic
  basis, whose coordinates bring a symplectic form to its standard expression).
  [ref: arnold_mechanics]
* Wikipedia contributors, Symplectic vector space, section Standard symplectic space (the
  standard symplectic form on `ℝ²ⁿ`, and the basis in which a symplectic form becomes standard).
  <https://en.wikipedia.org/wiki/Symplectic_vector_space#Standard_symplectic_space>.
  [ref: wikipedia_symplectic_vector_space]

-/

@[expose] public section

namespace Space

noncomputable section

open scoped InnerProductSpace

/-!

## A. The symplectic form

-/

/-- The standard symplectic form on the phase space `ℝ²ⁿ = ℝⁿ × ℝⁿ`,
`Π((q, p), (q', p')) = q·p' - p·q'` (Dereziński, Section 3.2). -/
def symplecticForm (n : ℕ) : LinearMap.BilinForm ℝ (Space n × Space n) :=
  (innerₗ (Space n)).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.snd ℝ _ _) -
    (innerₗ (Space n)).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

@[simp]
lemma symplecticForm_apply {n : ℕ} (x y : Space n × Space n) :
    symplecticForm n x y = ⟪x.1, y.2⟫_ℝ - ⟪x.2, y.1⟫_ℝ := rfl

/-- The symplectic form is antisymmetric: `Π(x, x) = 0` for every phase-space vector. -/
lemma symplecticForm_isAlt (n : ℕ) : (symplecticForm n).IsAlt := fun x => by
  simp [real_inner_comm]

/-- Multiplying the momentum coefficients of two phase-space vectors by `c` multiplies their
symplectic form by `c`. -/
lemma symplecticForm_smul_snd {n : ℕ} (c : ℝ) (x y : Space n × Space n) :
    symplecticForm n (x.1, c • x.2) (y.1, c • y.2) = c * symplecticForm n x y := by
  simp [inner_smul_left, inner_smul_right, mul_sub]

/-- The symplectic form `Π` is nondegenerate: only `x = 0` satisfies `Π(x, y) = 0` for every
phase-space vector `y`. So every nonzero combination of positions and momenta fails to commute with
some other combination. -/
lemma symplecticForm_nondegenerate (n : ℕ) : (symplecticForm n).Nondegenerate := by
  refine ⟨fun x h => Prod.ext ?_ ?_, fun x h => Prod.ext ?_ ?_⟩
  · simpa using h (0, x.1)
  · simpa using h (x.2, 0)
  · simpa using h (0, x.1)
  · simpa using h (x.2, 0)

/-!

## B. Canonical coordinates

-/

/-- Every finite-dimensional real vector space `V` with a symplectic form `ω` has canonical
coordinates. These are a linear isomorphism `φ` from `V` to the phase space `ℝⁿ × ℝⁿ`, for some `n`,
that turns `ω` into the standard symplectic form `Π((q, p), (q', p')) = q·p' - p·q'`. This means
`Π(φ(x), φ(y)) = ω(x, y)` for all vectors `x` and `y` of `V`. The basis vectors of `V` that `φ`
sends to the unit vectors of position and momentum form a symplectic basis. Arnold, section 41,
proves that such a basis exists. -/
lemma exists_linearEquiv_symplecticForm_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} (hω : ω.IsAlt) (h : ω.Nondegenerate) :
    ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] Space n × Space n),
      ∀ x y, symplecticForm n (φ x) (φ y) = ω x y := by
  obtain ⟨n, b, hee, hff, hef⟩ := hω.exists_symplectic_basis h
  let φ : V ≃ₗ[ℝ] Space n × Space n :=
    b.equiv (basis.toBasis.prod basis.toBasis) (Equiv.refl _)
  have hfe (i j) : ω (b (.inr i)) (b (.inl j)) = if i = j then -1 else 0 := by
    rw [← hω.neg_eq, hef, ite_cond_congr (propext eq_comm)]
    split_ifs <;> simp
  have hφ : (symplecticForm n).compl₁₂ φ.toLinearMap φ.toLinearMap = ω := by
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [φ, hee, hff, hef, hfe, basis_apply, eq_comm]
    split_ifs <;> simp
  exact ⟨n, φ, fun x y => by simpa using LinearMap.congr_fun₂ hφ x y⟩

end

end Space
