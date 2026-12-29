/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Operators.Commutation
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.LinearObservable
/-!

# The field operators `q·Q + p·P` of the Schrödinger representation

## i. Overview

A particle in `n` dimensions has position operators `Q_j` and momentum operators `P_j`. Pairing
them with a phase-space vector `x = (q, p) ∈ ℝ²ⁿ` gives the field operator
`A_S(q, p) = q·Q + p·P`. The canonical commutation relations `[Q_j, P_k] = i δ_jk` then take the
form `[A_S(x), A_S(y)] = iΠ(x, y)`, with `Π` the standard symplectic form of
`Space.symplecticForm`.

In the Schrödinger representation the Hilbert space is `L²(ℝⁿ)`, here `SpaceDHilbertSpace n`. The
operator `Q_j` multiplies a wavefunction by `r_j`, and `P_j = -i∂_j`. These operators are unbounded,
so they act on a common dense subspace that they map into itself: the Schwartz functions.

We use units with `ℏ = 1`, as is usual for the canonical commutation relations, so `P_j` is
Physlib's momentum operator `𝐩 j` divided by `ℏ`. The phase space `ℝ²ⁿ` is `Space n × Space n`.

The field operators are real-linear in `x`, symmetric, and satisfy the canonical commutation
relations on the Schwartz functions. So they form a Hilbert space representation of the CCR:
a real-linear map from phase space to symmetric operators on a common dense subspace mapped into
itself, with `[A(x), A(y)] = iΠ(x, y)` there. Each of these facts follows from the corresponding
fact for Physlib's `𝐱 j` and `𝐩 j`. The representation is
`CCRRepresentation.schrodingerRepresentation`.

For Dirac’s correspondence we treat the reduced Planck constant `ℏ` as a real parameter.
To obtain momentum `-iℏ∇`, we multiply the momentum coefficient of each phase-space vector
by `ℏ` and leave its position coefficient unchanged.

## ii. Key results

- `schrodingerRepresentationFieldCLM` : `A_S(q, p) = q·Q + p·P` acting on Schwartz functions.
- `schrodingerRepresentationFieldCLM_apply` :
  `(A_S(q, p) ψ)(r) = Σ_j (q_j r_j ψ(r) - i p_j ∂_j ψ(r))`.
- `schrodingerRepresentationFieldCLM_apply_eq_fderiv` :
  `(A_S(q, p) ψ)(r) = (q·r) ψ(r) - i (p·∇)ψ(r)`.
- `schrodingerRepresentationFieldCLM_basis_zero`, `schrodingerRepresentationFieldCLM_zero_basis` :
  the field operators of the unit phase-space vectors are `Q_j` and `P_j`.
- `schrodingerRepresentationFieldCLM_smul_add_smul` : `A_S(r x + s y) = r A_S(x) + s A_S(y)`.
- `schrodingerRepresentationFieldOperator` : `A_S(q, p)` as an operator on `L²(ℝⁿ)` with the
  Schwartz functions as its domain.
- `schrodingerRepresentationFieldOperator_zero_hbar_basis` : Physlib's momentum operator `𝓟 j` is a
  field operator.
- `schrodingerRepresentationFieldOperator_hasDenseDomain` : this domain is dense.
- `schrodingerRepresentationFieldOperator_isSymmetric` : `⟨A_S(x) u, v⟩ = ⟨u, A_S(x) v⟩`.
- `schrodingerRepresentationFieldCLM_commutation` : `[A_S(x), A_S(y)] = iΠ(x, y)`.
- `schrodingerRepresentationFieldCLM_dirac_correspondence` : with momentum scaled by `ℏ`,
  the commutator is `iℏ` times the classical Poisson bracket times the identity.

## iii. Table of contents

- A. The field operator on Schwartz functions
- B. The field operator on the Hilbert space
- C. The canonical commutation relations

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21
  (Poisson brackets), pp. 86–87.
  <https://books.google.com/books?id=XehUpGiM6FIC&pg=PA86>
  [ref: dirac_principles_1958]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation, with position acting by multiplication
  and momentum by `-i∇`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS2. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the canonical commutation
  relations of position and momentum, and the Weyl relations obtained from them by a formal
  computation). [ref: hall2013quantum]
* Wikipedia contributors, Canonical commutation relation, introduction (the relations
  between the components of position and momentum, here `[Q_j, P_k] = i δ_jk` in units with
  `ℏ = 1`).
  <https://en.wikipedia.org/wiki/Canonical_commutation_relation>.
  [ref: wikipedia_canonical_commutation_relation]

-/

@[expose] public section

namespace QuantumMechanics

noncomputable section

open Complex Constants Space MeasureTheory KroneckerDelta
open SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap InnerProductSpace

variable {n : ℕ}

/-!

## A. The field operator on Schwartz functions

-/

/-- The field operator `A_S(q, p) = q·Q + p·P` of the Schrödinger representation, acting on
Schwartz functions, where `Q_j` is multiplication by `r_j` and `P_j = -i∂_j` (units `ℏ = 1`).
The name refers to the Schrödinger representation of the canonical commutation relations, not to
the Schrödinger quantum field `ψ̂(r)` of non-relativistic many-body theory. -/
def schrodingerRepresentationFieldCLM (x : Space n × Space n) :
    𝓢(Space n, ℂ) →L[ℂ] 𝓢(Space n, ℂ) :=
  ∑ j, ((x.1 j : ℂ) • 𝐱 j + ((x.2 j : ℂ) / ℏ) • 𝐩 j)

/-- The field operator acts on a wavefunction as
`(A_S(q, p) ψ)(r) = Σ_j (q_j r_j ψ(r) - i p_j ∂_j ψ(r))`. -/
lemma schrodingerRepresentationFieldCLM_apply (x : Space n × Space n) (ψ : 𝓢(Space n, ℂ))
    (r : Space n) :
    schrodingerRepresentationFieldCLM x ψ r = ∑ j, (x.1 j * r j * ψ r - I * x.2 j * ∂[j] ψ r) := by
  simp only [schrodingerRepresentationFieldCLM, _root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, positionCLM_apply, momentumCLM_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- The field operator in vector notation,
`(A_S(q, p) ψ)(r) = (q·r) ψ(r) - i (p·∇)ψ(r)`, where `(p·∇)ψ(r)` is the derivative of the
wavefunction at `r` in the direction `p`. -/
lemma schrodingerRepresentationFieldCLM_apply_eq_fderiv (x : Space n × Space n)
    (ψ : 𝓢(Space n, ℂ)) (r : Space n) :
    schrodingerRepresentationFieldCLM x ψ r = ⟪x.1, r⟫_ℝ * ψ r - I * fderiv ℝ ψ r x.2 := by
  rw [schrodingerRepresentationFieldCLM_apply, Finset.sum_sub_distrib, fderiv_eq_sum_deriv,
    Space.inner_eq_sum, Finset.mul_sum, ofReal_sum, Finset.sum_mul]
  simp [mul_assoc]

/-- The field operator is real-linear in the phase-space vector:
`A_S(r x + s y) = r A_S(x) + s A_S(y)`. -/
lemma schrodingerRepresentationFieldCLM_smul_add_smul (r s : ℝ) (x y : Space n × Space n) :
    schrodingerRepresentationFieldCLM (r • x + s • y) =
      (r : ℂ) • schrodingerRepresentationFieldCLM x +
        (s : ℂ) • schrodingerRepresentationFieldCLM y := by
  ext ψ q
  simp only [schrodingerRepresentationFieldCLM_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Space.add_apply, Space.smul_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The field operator of the unit phase-space vector `(basis j, 0)` is the position operator `𝐱 j`
along the `j`-th axis. -/
lemma schrodingerRepresentationFieldCLM_basis_zero (j : Fin n) :
    schrodingerRepresentationFieldCLM (basis j, 0) = 𝐱 j := by
  ext ψ r
  simp [schrodingerRepresentationFieldCLM_apply_eq_fderiv]

/-- The field operator of the unit phase-space vector `(0, basis j)` is the momentum operator
`-i∂_j` along the `j`-th axis, which is Physlib's momentum operator `𝐩 j` divided by `ℏ`. -/
lemma schrodingerRepresentationFieldCLM_zero_basis (j : Fin n) :
    schrodingerRepresentationFieldCLM (0, basis j) = (ℏ : ℂ)⁻¹ • 𝐩 j := by
  ext ψ r
  simp [schrodingerRepresentationFieldCLM_apply_eq_fderiv, Space.deriv_eq]
  field_simp

/-- The field operator is symmetric on Schwartz functions, with the `L²` inner product:
`⟨A_S(x) f, g⟩ = ⟨f, A_S(x) g⟩`. It is a real combination of the symmetric operators
`Q_j` and `P_j`. -/
lemma schrodingerRepresentationFieldCLM_inner (x : Space n × Space n) (f g : 𝓢(Space n, ℂ)) :
    ⟪(schwartzEquiv volume (schrodingerRepresentationFieldCLM x f) : SpaceDHilbertSpace n),
      schwartzEquiv volume g⟫_ℂ =
      ⟪(schwartzEquiv volume f : SpaceDHilbertSpace n),
        schwartzEquiv volume (schrodingerRepresentationFieldCLM x g)⟫_ℂ := by
  simp only [schrodingerRepresentationFieldCLM, _root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, map_sum, map_add, map_smul, Submodule.coe_sum, Submodule.coe_add,
    Submodule.coe_smul, sum_inner, inner_sum, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, positionCLM_inner, momentumCLM_inner, map_div₀, Complex.conj_ofReal]

/-!

## B. The field operator on the Hilbert space

-/

/-- The field operator `A_S(q, p) = q·Q + p·P` as an operator on the Hilbert space `L²(ℝⁿ)`,
defined on the dense subspace of Schwartz functions. -/
def schrodingerRepresentationFieldOperator (x : Space n × Space n) :
    SpaceDHilbertSpace n →ₗ.[ℂ] SpaceDHilbertSpace n where
  domain := SchwartzSubmodule n
  toFun := (schwartzIncl volume).1 ∘ₗ (schrodingerRepresentationFieldCLM x).1 ∘ₗ
    (schwartzEquiv volume).symm.1

lemma schrodingerRepresentationFieldOperator_domain (x : Space n × Space n) :
    (schrodingerRepresentationFieldOperator x).domain = SchwartzSubmodule n := rfl

lemma schrodingerRepresentationFieldOperator_apply (x : Space n × Space n)
    (ψ : SchwartzSubmodule n) :
    schrodingerRepresentationFieldOperator x ψ =
      schwartzEquiv volume
        (schrodingerRepresentationFieldCLM x ((schwartzEquiv volume).symm ψ)) := rfl

/-- The field operator of the phase-space vector `(0, ℏ • basis j)` is Physlib's momentum operator
`𝓟 j` along the `j`-th axis, which carries the factor `ℏ`. -/
lemma schrodingerRepresentationFieldOperator_zero_hbar_basis (j : Fin n) :
    schrodingerRepresentationFieldOperator (0, (ℏ : ℝ) • basis j) = 𝓟 j := by
  have h : schrodingerRepresentationFieldCLM (0, (ℏ : ℝ) • basis j) = 𝐩 j := by
    ext ψ r
    simp [schrodingerRepresentationFieldCLM_apply_eq_fderiv, Space.deriv_eq, mul_assoc]
  refine LinearPMap.ext (schrodingerRepresentationFieldOperator_domain _) fun ψ hψ _ => ?_
  refine (schrodingerRepresentationFieldOperator_apply _ ⟨ψ, hψ⟩).trans ?_
  rw [h]
  exact (momentumOperator_apply j ⟨ψ, hψ⟩).symm

/-- The Schwartz functions, on which the field operator is defined, are dense in `L²(ℝⁿ)`. -/
lemma schrodingerRepresentationFieldOperator_hasDenseDomain (x : Space n × Space n) :
    (schrodingerRepresentationFieldOperator x).HasDenseDomain :=
  SchwartzSubmodule.dense n _

/-- The field operator is a symmetric operator on `L²(ℝⁿ)`: `⟨A_S(x) u, v⟩ = ⟨u, A_S(x) v⟩` for
all Schwartz functions `u` and `v`. -/
lemma schrodingerRepresentationFieldOperator_isSymmetric (x : Space n × Space n) :
    (schrodingerRepresentationFieldOperator x).IsSymmetric := by
  intro ψ φ
  obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective ψ
  obtain ⟨g, rfl⟩ := (schwartzEquiv volume).surjective φ
  simpa [schrodingerRepresentationFieldOperator_apply] using
    schrodingerRepresentationFieldCLM_inner x f g

/-!

## C. The canonical commutation relations

-/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical commutation relations for the field operators,
`[A_S(x), A_S(y)] = iΠ(x, y)` on Schwartz functions, with `Π` the standard symplectic form.
They follow from `[Q_j, P_k] = i δ_jk` and the commuting of the `Q_j`, and of the `P_j`. -/
lemma schrodingerRepresentationFieldCLM_commutation (x y : Space n × Space n) :
    ⁅schrodingerRepresentationFieldCLM x, schrodingerRepresentationFieldCLM y⁆ =
      (I * symplecticForm n x y) • ContinuousLinearMap.id ℂ 𝓢(Space n, ℂ) := by
  simp only [schrodingerRepresentationFieldCLM, sum_lie, lie_sum, add_lie, lie_add, smul_lie,
    lie_smul, position_commutation_position, momentum_commutation_momentum,
    position_commutation_momentum, ← lie_skew (𝐩 _) (𝐱 _)]
  simp only [kroneckerDelta, ite_smul, one_smul, zero_smul, smul_ite, smul_zero, zero_add,
    add_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_neg,
    Finset.sum_neg_distrib, symplecticForm_apply, Space.inner_eq_sum, smul_smul, ← neg_smul,
    ← add_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [ℏ_ofReal_ne_zero]
  ring

open ClassicalMechanics

/-- For any real value of the reduced Planck constant `ℏ`, the commutator on Schwartz
wavefunctions of two linear combinations of position and
momentum `-iℏ∇` is `iℏ` times the classical Poisson bracket of the corresponding observables
times the identity. -/
lemma schrodingerRepresentationFieldCLM_dirac_correspondence (ℏ : ℝ)
    (x y : Space n × Space n) (p q : Space n) :
    ⁅schrodingerRepresentationFieldCLM (x.1, ℏ • x.2),
      schrodingerRepresentationFieldCLM (y.1, ℏ • y.2)⁆ =
      (I * ℏ * poissonBracket (linearObservable x) (linearObservable y) p q) •
        ContinuousLinearMap.id ℂ 𝓢(Space n, ℂ) := by
  rw [schrodingerRepresentationFieldCLM_commutation, Space.symplecticForm_smul_snd ℏ x y]
  simp [mul_assoc]

end

end QuantumMechanics
