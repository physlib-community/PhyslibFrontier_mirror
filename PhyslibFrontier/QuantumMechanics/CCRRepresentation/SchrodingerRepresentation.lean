/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.OfWeylSystem
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.PolynomialRepresentation
public import PhyslibFrontier.QuantumMechanics.CCRSystem.PositionMomentum
public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.Basic
/-!

# The Schrödinger representation of the canonical commutation relations

## i. Overview

For a particle in `n` dimensions the phase space is `ℝ²ⁿ = ℝⁿ × ℝⁿ`. Its symplectic form is
`Π((q, p), (q', p')) = q·p' - p·q'`, which is `Space.symplecticForm`.

In the Schrödinger representation the Hilbert space is `L²(ℝⁿ)`. The position operator `Q_j`
multiplies a wavefunction by `r_j`. The momentum operator is `P_j = -i∂_j`, in units with `ℏ = 1`.
The field operator of a phase-space vector `(q, p)` is `A_S(q, p) = q·Q + p·P`.

These operators are defined on the Schwartz functions, which they map into themselves. There
they are symmetric and satisfy `[A_S(x), A_S(y)] = iΠ(x, y)`. So they form a Hilbert space
representation of the canonical commutation relations, a `CCRRepresentation`.

The field operators are not self-adjoint on the Schwartz functions, but their closures are. The
closure of `A_S(x)` is the generator of the Weyl operators `t ↦ W_S(t x)` of
`WeylSystem.schrodingerRepresentation`. This is the meaning of `W_S(t x) = e^{it A̅_S(x)}`. It
links the Schrödinger representation of the canonical commutation relations to that of the Weyl
relations.

The Weyl operators `W_S` also give field operators on their smooth vectors, by
`CCRRepresentation.ofWeylSystem`. On the Schwartz functions these are again `A_S(x)`.

The polynomial canonical commutation relations (CCR) algebra has position operators
`(ccrSystem ω).position j` and momentum operators `(ccrSystem ω).momentum j`, for
`ω = Space.symplecticForm n`. In the Schrödinger representation the position operator acts as
Physlib's `𝓧 volume j` on the Schwartz functions. The momentum operator acts as `ℏ⁻¹ • 𝓟 j`, because
Physlib's momentum operator `𝓟 j` is `-iℏ∂_j`.

## ii. Key results

- `CCRRepresentation.schrodingerRepresentation` : the field operators `A_S(q, p) = q·Q + p·P` on
  the Schwartz functions, as a Hilbert space representation of the CCR.
- `CCRRepresentation.schrodingerRepresentation_apply_schwartzEquiv` : its action on a Schwartz
  function.
- `CCRRepresentation.closure_fieldOperator_schrodingerRepresentation` : the closure of `A_S(x)`
  generates the Weyl operators `W_S(t x)`.
- `CCRRepresentation.fieldOperator_schrodingerRepresentation_isEssentiallySelfAdjoint` : the
  closure of `A_S(x)` is self-adjoint.
- `CCRRepresentation.closure_fieldOperator_ofWeylSystem_schrodingerRepresentation` : the field
  operators recovered from the Weyl operators `W_S` have the same closures as `A_S(x)`.
- `CCRRepresentation.fieldOperator_schrodingerRepresentation_le_fieldOperator_ofWeylSystem` : on
  the Schwartz functions the field operators recovered from `W_S` are `A_S(x)`.
- `CCRRepresentation.polynomialOperator_schrodingerRepresentation_position_le`,
  `CCRRepresentation.polynomialOperator_schrodingerRepresentation_momentum` : the position and
  momentum operators of the polynomial CCR algebra act as Physlib's `𝓧 volume j` and `ℏ⁻¹ • 𝓟 j`.

## iii. Table of contents

- A. The Schrödinger representation
- B. The field operators generate the Weyl operators
- C. The field operators recovered from the Weyl operators
- D. Position and momentum

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operator of a phase-space vector `x` as the self-adjoint
  generator of the group `t ↦ W_S(t x)`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]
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

namespace CCRRepresentation

noncomputable section

open Complex MeasureTheory
open SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

/-!

## A. The Schrödinger representation

-/

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The Schrödinger representation of the canonical commutation relations. The Hilbert space is
`L²(ℝⁿ)` and the common domain is the Schwartz functions. The field operator of the phase-space
vector `(q, p)` is `A_S(q, p) = q·Q + p·P`. Here `Q_j` is multiplication by `r_j` and
`P_j = -i∂_j`. -/
def schrodingerRepresentation (n : ℕ) :
    CCRRepresentation (Space.symplecticForm n) (SpaceDHilbertSpace n) where
  domain := SchwartzSubmodule n
  dense_domain' := SchwartzSubmodule.dense n volume
  toLinearMap :=
    { toFun x := (schwartzEquiv volume).conjAlgEquiv ℂ
        (schrodingerRepresentationFieldCLM x).toLinearMap
      map_add' x y := by
        have h := schrodingerRepresentationFieldCLM_smul_add_smul 1 1 x y
        simp only [one_smul, ofReal_one] at h
        rw [h, ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' r x := by
        have h := schrodingerRepresentationFieldCLM_smul_add_smul r 0 x 0
        simp only [zero_smul, add_zero, ofReal_zero] at h
        rw [h, ContinuousLinearMap.toLinearMap_smul, map_smul]
        exact LinearMap.ext fun ψ => Subtype.ext (Complex.coe_smul r _) }
  inner_apply_left' x u v := schrodingerRepresentationFieldOperator_isSymmetric x u v
  commutation_relation' x y := by
    have h : (schrodingerRepresentationFieldCLM x).toLinearMap *
        (schrodingerRepresentationFieldCLM y).toLinearMap -
        (schrodingerRepresentationFieldCLM y).toLinearMap *
          (schrodingerRepresentationFieldCLM x).toLinearMap =
        (I * Space.symplecticForm n x y) • (1 : Module.End ℂ 𝓢(Space n, ℂ)) :=
      LinearMap.ext fun f => DFunLike.congr_fun
        ((Ring.lie_def _ _).symm.trans (schrodingerRepresentationFieldCLM_commutation x y)) f
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_mul, ← map_mul, ← map_sub, h, map_smul, map_one]

variable {n : ℕ}

lemma schrodingerRepresentation_domain :
    (schrodingerRepresentation n).domain = SchwartzSubmodule n := rfl

/-- The field operator `A_S(x)` of the Schrödinger representation acts on the state of a Schwartz
function `f` as it acts on `f`. -/
lemma schrodingerRepresentation_apply_schwartzEquiv (x : Space n × Space n)
    (f : 𝓢(Space n, ℂ)) :
    schrodingerRepresentation n x (schwartzEquiv volume f) =
      schwartzEquiv volume (schrodingerRepresentationFieldCLM x f) :=
  congrArg (fun g => schwartzEquiv volume (schrodingerRepresentationFieldCLM x g))
    ((schwartzEquiv volume).symm_apply_apply f)

/-- The field operator of the Schrödinger representation, as an operator on `L²(ℝⁿ)`, is `A_S(x)`
on the Schwartz functions. -/
lemma fieldOperator_schrodingerRepresentation (x : Space n × Space n) :
    (schrodingerRepresentation n).fieldOperator x = schrodingerRepresentationFieldOperator x :=
  rfl

/-!

## B. The field operators generate the Weyl operators

-/

/-- In the Schrödinger representation, the closure of the field operator `A_S(x)` of a phase-space
vector `x` is the generator of the Weyl operators `t ↦ W_S(t x)`. -/
lemma closure_fieldOperator_schrodingerRepresentation (x : Space n × Space n) :
    ((schrodingerRepresentation n).fieldOperator x).closure =
      (WeylSystem.schrodingerRepresentation n).generator x := by
  rw [fieldOperator_schrodingerRepresentation, WeylSystem.generator_schrodingerRepresentation]

/-- In the Schrödinger representation, the closure of each field operator `A_S(x)` is
self-adjoint. -/
lemma fieldOperator_schrodingerRepresentation_isEssentiallySelfAdjoint (x : Space n × Space n) :
    ((schrodingerRepresentation n).fieldOperator x).IsEssentiallySelfAdjoint := by
  rw [LinearPMap.isEssentiallySelfAdjoint_def, closure_fieldOperator_schrodingerRepresentation]
  exact WeylSystem.isSelfAdjoint_generator _ x (Space.symplecticForm_isAlt n)
    (WeylSystem.schrodingerRepresentation_isRegular n)

/-!

## C. The field operators recovered from the Weyl operators

-/

/-- The field operator `A_S(x)` on the Schwartz functions is a restriction of the field operator of
the phase-space vector `x` recovered from the Weyl operators on the smooth vectors. -/
lemma fieldOperator_schrodingerRepresentation_le_fieldOperator_ofWeylSystem
    (x : Space n × Space n) :
    (schrodingerRepresentation n).fieldOperator x ≤
      (ofWeylSystem (WeylSystem.schrodingerRepresentation n) (Space.symplecticForm_isAlt n)
        (WeylSystem.schrodingerRepresentation_isRegular n)).fieldOperator x :=
  fieldOperator_le_fieldOperator_ofWeylSystem _ _ _
    WeylSystem.schrodingerRepresentationFieldOperator_le_generator x

/-- In the Schrödinger representation, the field operator of a phase-space vector `x` recovered from
the Weyl operators on the smooth vectors and `A_S(x)` on the Schwartz functions have the same
closure. -/
lemma closure_fieldOperator_ofWeylSystem_schrodingerRepresentation (x : Space n × Space n) :
    ((ofWeylSystem (WeylSystem.schrodingerRepresentation n) (Space.symplecticForm_isAlt n)
      (WeylSystem.schrodingerRepresentation_isRegular n)).fieldOperator x).closure =
      ((schrodingerRepresentation n).fieldOperator x).closure := by
  rw [closure_fieldOperator_ofWeylSystem, closure_fieldOperator_schrodingerRepresentation]

/-!

## D. Position and momentum

-/

open PolynomialCCRAlgebra Constants

/-- The position operator of the polynomial CCR algebra along the `j`-th axis acts on Schwartz
functions as Physlib's `𝐱 j`, multiplication by the `j`-th coordinate. -/
lemma polynomialRepresentation_schrodingerRepresentation_position (j : Fin n) (f : 𝓢(Space n, ℂ)) :
    (schrodingerRepresentation n).polynomialRepresentation
      ((ccrSystem (Space.symplecticForm n)).position j) (schwartzEquiv volume f) =
      schwartzEquiv volume (𝐱 j f) := by
  rw [CCRSystem.position_eq, polynomialRepresentation_ccrSystem,
    schrodingerRepresentation_apply_schwartzEquiv, schrodingerRepresentationFieldCLM_basis_zero]

/-- The momentum operator of the polynomial CCR algebra along the `j`-th axis acts on Schwartz
functions as Physlib's momentum operator `𝐩 j` divided by `ℏ`. -/
lemma polynomialRepresentation_schrodingerRepresentation_momentum (j : Fin n) (f : 𝓢(Space n, ℂ)) :
    (schrodingerRepresentation n).polynomialRepresentation
      ((ccrSystem (Space.symplecticForm n)).momentum j) (schwartzEquiv volume f) =
      schwartzEquiv volume ((ℏ : ℂ)⁻¹ • 𝐩 j f) := by
  rw [CCRSystem.momentum_eq, polynomialRepresentation_ccrSystem,
    schrodingerRepresentation_apply_schwartzEquiv, schrodingerRepresentationFieldCLM_zero_basis]
  rfl

/-- The position operator of the polynomial CCR algebra along the `j`-th axis acts on `L²(ℝⁿ)` as
the restriction of Physlib's self-adjoint position operator `𝓧 volume j` to the Schwartz
functions. -/
lemma polynomialOperator_schrodingerRepresentation_position_le (j : Fin n) :
    (schrodingerRepresentation n).polynomialOperator
      ((ccrSystem (Space.symplecticForm n)).position j) ≤ 𝓧 volume j := by
  have hdomain := mulOperator_domain_ge_of_hasTemperateGrowth
    (Complex.ofRealCLM ∘L Space.coordCLM j).hasTemperateGrowth volume
  refine ⟨hdomain, fun u v huv => ?_⟩
  obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective u
  refine (congrArg Subtype.val
    (polynomialRepresentation_schrodingerRepresentation_position j f)).trans (Lp.ext ?_)
  filter_upwards [schwartzEquiv_coe_ae (μ := volume) (𝐱 j f), mulOperator_apply_ae v,
    schwartzEquiv_coe_ae (μ := volume) f] with r h₁ h₂ h₃
  refine h₁.trans (.trans ?_ h₂.symm)
  rw [Pi.smul_apply', ← huv, h₃]
  simp [Space.coordCLM_apply, Space.coord_apply]

/-- The momentum operator of the polynomial CCR algebra along the `j`-th axis acts on `L²(ℝⁿ)` as
Physlib's momentum operator `𝓟 j` divided by `ℏ`. -/
lemma polynomialOperator_schrodingerRepresentation_momentum (j : Fin n) :
    (schrodingerRepresentation n).polynomialOperator
      ((ccrSystem (Space.symplecticForm n)).momentum j) = (ℏ : ℂ)⁻¹ • 𝓟 j := by
  refine LinearPMap.ext rfl fun u hu hu' => ?_
  obtain ⟨f, hf⟩ := (schwartzEquiv volume).surjective ⟨u, hu⟩
  obtain rfl : (schwartzEquiv volume f : SpaceDHilbertSpace n) = u := congrArg Subtype.val hf
  refine (congrArg Subtype.val
    (polynomialRepresentation_schrodingerRepresentation_momentum j f)).trans ?_
  rw [LinearPMap.smul_apply, _root_.map_smul]
  refine congrArg (fun g => (ℏ : ℂ)⁻¹ • (schwartzEquiv volume (𝐩 j g) : SpaceDHilbertSpace n)) ?_
  exact ((schwartzEquiv volume).symm_apply_apply f).symm

/-- The Schrödinger representation of the polynomial CCR algebra on Schwartz functions
is faithful. -/
lemma injective_polynomialRepresentation_schrodingerRepresentation (n : ℕ) :
    Function.Injective (schrodingerRepresentation n).polynomialRepresentation := by
  have := (WeylSystem.schrodingerRepresentation_isIrreducible n).nontrivial
  exact (schrodingerRepresentation n).injective_polynomialRepresentation

end

end CCRRepresentation

end QuantumMechanics
