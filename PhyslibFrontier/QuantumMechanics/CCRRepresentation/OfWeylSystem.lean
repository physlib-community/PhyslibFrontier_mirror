/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.SmoothVectors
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

## ii. Key results

- `CCRRepresentation.ofWeylSystem` : the field operators of a regular Weyl system on the smooth
  vectors, as a Hilbert space representation of the CCR.
- `CCRRepresentation.fieldOperator_ofWeylSystem_le_generator` : they are restrictions of the
  generators of the Weyl operators.
- `CCRRepresentation.closure_fieldOperator_ofWeylSystem` : the closure of the field operator of `x`
  is the generator of `t ↦ W(t x)`.
- `CCRRepresentation.fieldOperator_ofWeylSystem_isEssentiallySelfAdjoint` : this closure is
  self-adjoint.

## iii. Table of contents

- A. The field operators on the smooth vectors
- B. The field operators generate the Weyl operators

## iv. References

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

end

end CCRRepresentation

end QuantumMechanics
