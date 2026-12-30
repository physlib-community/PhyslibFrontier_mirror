/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Calculus.LineDeriv
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.Intertwining
/-!

# The canonical commutation relations from a regular Weyl system

## i. Overview

The Weyl relations `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` are the exponentiated form of the
canonical commutation relations (CCR) `[A(x), A(y)] = iω(x, y) 1`. Here we go back from the first
to the second.

Let `W` be a regular Weyl system on a Hilbert space, for a finite-dimensional phase space. By
Stone's theorem each phase-space vector `x` has a self-adjoint field operator `Φ(x)`, the generator
of `t ↦ W(t x)`. The field operators are unbounded and have different domains. All of them are
defined on the smooth vectors, the states `ψ` for which `W(x) ψ` is smooth in `x`. The smooth
vectors are dense, and each `Φ(x)` maps them into themselves.

On the smooth vectors, `Φ(x)` is a derivative of the Weyl operators in the direction `x`. The
commutator `[Φ(x), Φ(y)]` compares two second derivatives. These agree, since the order of the
derivatives does not matter. Only the phase of the Weyl relations is left, and it gives `iω(x, y)`.
So the field operators on the smooth vectors form a `CCRRepresentation`.

Nothing is lost by working on the smooth vectors, because the closure of each field operator there
is the self-adjoint operator `Φ(x)`.

The smooth vectors are also the largest possible common domain. Suppose that the field operators of
some `CCRRepresentation` are restrictions of the generators `Φ(x)`. Then every state of its common
domain is a smooth vector. For a state `ψ` of the common domain, the derivative of `W(z) ψ` in the
direction `x` is `i W(z) Φ(x) ψ + (i ω(z, x) / 2) W(z) ψ`. The state `Φ(x) ψ` is again in the common
domain. So the derivative can itself be differentiated, and so on to every order.

A Weyl operator `W(y)` displaces the field operators by constants. The expectation value of `Φ(x)`
in the state `W(y) ψ` is its value in `ψ` minus `ω(x, y) ‖ψ‖²`.

## ii. Key results

- `CCRRepresentation.ofWeylSystem` : the field operators of a regular Weyl system on the smooth
  vectors, as a Hilbert space representation of the CCR.
- `CCRRepresentation.fieldOperator_ofWeylSystem_le_generator` : they are restrictions of the
  generators of the Weyl operators.
- `CCRRepresentation.closure_fieldOperator_ofWeylSystem` : the closure of the field operator of `x`
  is the generator of `t ↦ W(t x)`.
- `CCRRepresentation.fieldOperator_ofWeylSystem_isEssentiallySelfAdjoint` : this closure is
  self-adjoint.
- `CCRRepresentation.ofWeylSystem_apply_weylSystem_apply` : the Weyl operators displace the field
  operators, `Φ(x) W(y) ψ = W(y) (Φ(x) ψ - ω(x, y) ψ)`.
- `CCRRepresentation.inner_ofWeylSystem_apply_weylSystem_apply` : the expectation value of `Φ(x)`
  in the state `W(y) ψ`.
- `CCRRepresentation.domain_le_smoothVectors` : a common domain on which the field operators are
  restrictions of the generators consists of smooth vectors.
- `CCRRepresentation.fieldOperator_le_fieldOperator_ofWeylSystem` : the field operators on such a
  domain are restrictions of those on the smooth vectors.
- `CCRRepresentation.mem_graph_fieldOperator_iff_of_intertwining` : transport of the fields
  under a unitary change of representation and a linear change of phase-space coordinates.

## iii. Table of contents

- A. The field operators on the smooth vectors
- B. The field operators generate the Weyl operators
- C. The Weyl operators displace the field operators
- D. The smooth vectors are the largest common domain
- E. Unitary transport of the fields

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem).
  <https://doi.org/10.1007/978-1-4614-7116-5_14>. [ref: hall2013quantum]

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operators of a regular representation and their commutation
  relations), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]
* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (Stone's theorem and Theorem VIII.10). [ref: Reed1972]

-/

@[expose] public section

namespace QuantumMechanics

namespace CCRRepresentation

noncomputable section

open Complex WeylSystem
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (W : WeylSystem ω (H →L[ℂ] H)) (hω : ω.IsAlt) (hW : W.IsRegular)

/-!

## A. The field operators on the smooth vectors

-/

/-- The Hilbert space representation of the canonical commutation relations given by a regular Weyl
system `W` with an antisymmetric form on a finite-dimensional phase space. The common domain is the
smooth vectors of `W`. The field operator of a phase-space vector `x` sends a smooth vector `ψ` to
`-i` times the derivative of `W(z) ψ` in the direction `x` at `z = 0`. -/
def ofWeylSystem : CCRRepresentation ω H where
  domain := W.smoothVectors
  dense_domain' := W.dense_smoothVectors hω hW
  toLinearMap :=
    { toFun x :=
        { toFun ψ := ⟨-I • fderiv ℝ (fun z => W z ψ) 0 x,
            W.smoothVectors.smul_mem _ (W.fderiv_apply_mem_smoothVectors x ψ.2)⟩
          map_add' ψ φ := by
            have h := fderiv_fun_add (differentiable_of_mem_smoothVectors ψ.2 0)
              (differentiable_of_mem_smoothVectors φ.2 0)
            ext
            simp [h]
          map_smul' c ψ := by
            have h := fderiv_fun_const_smul (differentiable_of_mem_smoothVectors ψ.2 0) c
            ext
            simp [h, smul_comm c] }
      map_add' x y := by ext; simp
      map_smul' r x := by ext; simp [smul_comm r] }
  inner_apply_left' x u v := by
    obtain ⟨u', hu, hΦu⟩ := (LinearPMap.mem_graph_iff _).1
      (W.mem_graph_generator_of_mem_smoothVectors x u.2)
    obtain ⟨v', hv, hΦv⟩ := (LinearPMap.mem_graph_iff _).1
      (W.mem_graph_generator_of_mem_smoothVectors x v.2)
    have h := W.generator_isFormalAdjoint x u' v'
    rwa [hu, hv, hΦu, hΦv] at h
  commutation_relation' x y := by
    have hd (z : V) (ψ : W.smoothVectors) := fderiv_fun_const_smul
      (differentiable_of_mem_smoothVectors (W.fderiv_apply_mem_smoothVectors z ψ.2) 0) I
    ext ψ
    simpa [hd, smul_smul, neg_add_eq_sub] using
      congrArg Neg.neg (W.fderiv_apply_fderiv_apply_sub hω x y ψ.2)

/-- The field operator of a phase-space vector `x` sends a smooth vector `ψ` of the Weyl system to
`-i` times the derivative of `W(z) ψ` in the direction `x` at `z = 0`. -/
lemma ofWeylSystem_apply (x : V) (ψ : W.smoothVectors) :
    (ofWeylSystem W hω hW x ψ : H) = -I • fderiv ℝ (fun z => W z ψ) 0 x := rfl

/-- The common domain of the field operators of a regular Weyl system is its smooth vectors. -/
lemma ofWeylSystem_domain : (ofWeylSystem W hω hW).domain = W.smoothVectors := rfl

/-!

## B. The field operators generate the Weyl operators

-/

/-- The field operator of a phase-space vector `x` on the smooth vectors is a restriction of the
generator of the Weyl operators `t ↦ W(t x)`. -/
lemma fieldOperator_ofWeylSystem_le_generator (x : V) :
    (ofWeylSystem W hω hW).fieldOperator x ≤ W.generator x := by
  refine LinearPMap.le_of_le_graph fun u hu => ?_
  obtain ⟨ψ, hψ, hΦ⟩ := (LinearPMap.mem_graph_iff _).1 hu
  rw [← Prod.mk.eta (p := u), ← hψ, ← hΦ]
  exact W.mem_graph_generator_of_mem_smoothVectors x ψ.2

variable {W} in
lemma mem_graph_fieldOperator_ofWeylSystem_iff (hω : ω.IsAlt) (hW : W.IsRegular)
    (x : V) (ψ χ : H) :
    (ψ, χ) ∈ ((ofWeylSystem W hω hW).fieldOperator x).graph ↔
      ψ ∈ W.smoothVectors ∧ (ψ, χ) ∈ (W.generator x).graph := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u, hu, hv⟩
    dsimp at hu hv
    subst ψ χ
    exact ⟨u.2, W.mem_graph_generator_of_mem_smoothVectors x u.2⟩
  · rintro ⟨hψ, hg⟩
    exact ⟨⟨ψ, hψ⟩, rfl, (W.generator x).mem_graph_snd_inj
      (W.mem_graph_generator_of_mem_smoothVectors x hψ) hg rfl⟩

/-- The closure of the field operator of a phase-space vector `x` on the smooth vectors is the
generator of the Weyl operators `t ↦ W(t x)`. -/
lemma closure_fieldOperator_ofWeylSystem (x : V) :
    ((ofWeylSystem W hω hW).fieldOperator x).closure = W.generator x :=
  W.closure_eq_generator_of_le x hω hW ((ofWeylSystem W hω hW).fieldOperator_hasDenseDomain x)
    (fieldOperator_ofWeylSystem_le_generator W hω hW x)
    fun s _ hψ => W.apply_mem_smoothVectors (s • x) hψ

/-- The field operators of a regular Weyl system on the smooth vectors are essentially
self-adjoint, so each of them determines a unique observable. -/
lemma fieldOperator_ofWeylSystem_isEssentiallySelfAdjoint (x : V) :
    ((ofWeylSystem W hω hW).fieldOperator x).IsEssentiallySelfAdjoint := by
  rw [LinearPMap.isEssentiallySelfAdjoint_def, closure_fieldOperator_ofWeylSystem]
  exact W.isSelfAdjoint_generator x hω hW

/-!

## C. The Weyl operators displace the field operators

-/

/-- For phase-space vectors `x` and `y`, the Weyl operator `W(y)` displaces the field operator
`Φ(x)` by a constant, `Φ(x) W(y) ψ = W(y) (Φ(x) ψ - ω(x, y) ψ)` for every smooth vector `ψ`. -/
lemma ofWeylSystem_apply_weylSystem_apply (x y : V) (ψ : W.smoothVectors) :
    (ofWeylSystem W hω hW x ⟨W y ψ, W.apply_mem_smoothVectors y ψ.2⟩ : H) =
      W y (ofWeylSystem W hω hW x ψ - (ω x y : ℂ) • (ψ : H)) :=
  (W.generator x).mem_graph_snd_inj
    (W.mem_graph_generator_of_mem_smoothVectors x (W.apply_mem_smoothVectors y ψ.2))
    (W.apply_mem_graph_generator x hω y (W.mem_graph_generator_of_mem_smoothVectors x ψ.2)) rfl

/-- For phase-space vectors `x` and `y`, displacing a smooth vector `ψ` with the Weyl operator
`W(y)` lowers the expectation value of the field operator `Φ(x)` by `ω(x, y) ‖ψ‖²`. -/
lemma inner_ofWeylSystem_apply_weylSystem_apply (x y : V) (ψ : W.smoothVectors) :
    ⟪W y ψ, (ofWeylSystem W hω hW x ⟨W y ψ, W.apply_mem_smoothVectors y ψ.2⟩ : H)⟫_ℂ =
      ⟪(ψ : H), (ofWeylSystem W hω hW x ψ : H)⟫_ℂ - ω x y * ‖(ψ : H)‖ ^ 2 := by
  rw [ofWeylSystem_apply_weylSystem_apply, inner_apply_apply, hω y, sub_self, apply_zero,
    one_apply_eq_self, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp

/-!

## D. The smooth vectors are the largest common domain

-/

include hω hW in
/-- If the field operators of a representation of the canonical commutation relations are
restrictions of the generators of a regular Weyl system, then every state of its common domain is a
smooth vector of the Weyl system. -/
lemma domain_le_smoothVectors {A : CCRRepresentation ω H}
    (hA : ∀ x, A.fieldOperator x ≤ W.generator x) : A.domain ≤ W.smoothVectors := by
  have hgraph (x : V) (ψ : A.domain) : ((ψ : H), (A x ψ : H)) ∈ (W.generator x).graph :=
    LinearPMap.le_graph_of_le (hA x) ((A.fieldOperator x).mem_graph ψ)
  let D (ψ : A.domain) (z : V) : V →L[ℝ] H := LinearMap.toContinuousLinearMap
    { toFun x := I • W z (A x ψ) + (I * ω z x / 2) • W z ψ
      map_add' x y := by
        simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ofReal_add]
        module
      map_smul' r x := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply,
          Submodule.coe_smul_of_tower, ← coe_smul]
        module }
  have hD (n : ℕ) (hn : ∀ ψ : A.domain, ContDiff ℝ n fun z => W z ψ) (ψ : A.domain) :
      ContDiff ℝ n (D ψ) := by
    refine contDiff_clm_apply_iff.2 fun x => ?_
    have hωx : ContDiff ℝ n fun z => ω z x := (ω.flip x).toContinuousLinearMap.contDiff
    exact ((hn (A x ψ)).const_smul I).add
      (((contDiff_const.mul (ofRealCLM.contDiff.comp hωx)).div_const 2).smul (hn ψ))
  have hsmooth (n : ℕ) : ∀ ψ : A.domain, ContDiff ℝ n fun z => W z ψ := by
    induction n with
    | zero => exact fun ψ => contDiff_zero.2 (hW.continuous_apply hω ψ)
    | succ n ih =>
      exact fun ψ => contDiff_succ_iff_hasFDerivAt.2 ⟨D ψ, hD n ih ψ, fun z =>
        hasFDerivAt_of_hasLineDerivAt
          (.of_forall fun y x => W.hasLineDerivAt_apply x y (hgraph x ψ))
          (hD n ih ψ).continuous.continuousAt⟩
  exact fun ψ hψ => (W.mem_smoothVectors_iff).2 (contDiff_infty.2 fun n => hsmooth n ⟨ψ, hψ⟩)

/-- If the field operators of a representation of the canonical commutation relations are
restrictions of the generators of a regular Weyl system, then they are also restrictions of its
field operators on the smooth vectors. -/
lemma fieldOperator_le_fieldOperator_ofWeylSystem {A : CCRRepresentation ω H}
    (hA : ∀ x, A.fieldOperator x ≤ W.generator x) (x : V) :
    A.fieldOperator x ≤ (ofWeylSystem W hω hW).fieldOperator x := by
  refine ⟨domain_le_smoothVectors W hω hW hA, fun ψ φ h => ?_⟩
  rw [(hA x).2 (y := ⟨ψ, (hA x).1 ψ.2⟩) rfl,
    (fieldOperator_ofWeylSystem_le_generator W hω hW x).2
      (y := ⟨φ, (fieldOperator_ofWeylSystem_le_generator W hω hW x).1 φ.2⟩) rfl]
  exact congrArg _ (Subtype.ext h)

end

/-!

## E. Unitary transport of the fields

-/

open WeylSystem

variable? {V : Type*} [NormedPhaseSpace V] =>
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem ω (H →L[ℂ] H)}
variable? {V' : Type*} [NormedPhaseSpace V'] =>
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
variable [FiniteDimensional ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
variable? {H' : Type*} [QuantumHilbertSpace H'] =>
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
variable {W' : WeylSystem ω' (H' →L[ℂ] H')}
  {φ : V ≃ₗ[ℝ] V'} {U : H ≃ₗᵢ[ℂ] H'}
  (h : W.Intertwining W' φ U)

include h in
/-- A unitary intertwining regular Weyl systems identifies their CCR fields on smooth vectors. -/
lemma mem_graph_fieldOperator_iff_of_intertwining (hω : ω.IsAlt) (hW : W.IsRegular)
    (hω' : ω'.IsAlt) (hW' : W'.IsRegular) (x : V) (ψ χ : H) :
    (ψ, χ) ∈ ((ofWeylSystem W hω hW).fieldOperator x).graph ↔
      (U ψ, U χ) ∈ ((ofWeylSystem W' hω' hW').fieldOperator (φ x)).graph := by
  rw [mem_graph_fieldOperator_ofWeylSystem_iff, mem_graph_fieldOperator_ofWeylSystem_iff,
    mem_smoothVectors_iff_of_intertwining h, mem_graph_generator_iff_of_intertwining h]

end CCRRepresentation

end QuantumMechanics
