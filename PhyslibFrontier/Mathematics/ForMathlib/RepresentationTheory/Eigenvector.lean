/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.InnerProductSpace.LinearMap
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Eigenspace.Commute
/-!

# Common eigenvectors in norm-preserving representations

## i. Overview

Let `ρ` be a representation of a monoid on a complex normed space by norm-preserving maps.
Suppose a nonzero vector `x` is an eigenvector of every `ρ g`. Then its eigenvalues have
modulus one, and together they form a homomorphism from the monoid to the unit circle.

For a commutative group acting by norm-preserving maps on a finite-dimensional complex inner
product space there are enough common eigenvectors to form an orthonormal basis. More generally,
every subspace preserved by the group is spanned by an orthonormal set of common eigenvectors.
This is the simultaneous diagonalization of commuting unitary matrices.

## ii. Key results

- `Representation.exists_monoidHom_circle_forall_apply_eq_smul` : the eigenvalues of a common
  eigenvector form a homomorphism to the unit circle.
- `Representation.exists_orthonormal_span_eq_forall_exists_apply_eq_smul` : every invariant
  subspace is spanned by an orthonormal set of common eigenvectors.
- `Representation.exists_orthonormalBasis_forall_exists_apply_eq_smul` : there is an orthonormal
  basis of common eigenvectors.

## iii. Table of contents

- A. Eigenvalues of a common eigenvector
- B. Orthonormal bases of common eigenvectors

## iv. References

* Wikipedia, Unitary matrix, section Properties.
  <https://en.wikipedia.org/wiki/Unitary_matrix#Properties>. [ref: wikipedia_unitary_matrix]
* Wikipedia, Commuting matrices, section Characterizations and properties.
  <https://en.wikipedia.org/wiki/Commuting_matrices#Characterizations_and_properties>.
  [ref: wikipedia_commuting_matrices]

-/

@[expose] public section

namespace Representation

/-!

## A. Eigenvalues of a common eigenvector

-/

section Monoid

variable {G V : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The eigenvalues of a common eigenvector of a norm-preserving complex representation of a
monoid form a homomorphism from the monoid to the unit circle. -/
lemma exists_monoidHom_circle_forall_apply_eq_smul (ρ : Representation ℂ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {x : V} (hx : x ≠ 0) (h : ∀ g, ∃ a : ℂ, ρ g x = a • x) :
    ∃ χ : G →* Circle, ∀ g, ρ g x = (χ g : ℂ) • x := by
  choose a ha using h
  have hinj := smul_left_injective ℂ hx
  have h1 : a 1 = 1 := hinj (by
    simp only [← ha, map_one, one_apply_eq_self, one_smul])
  have hmul (g g' : G) : a (g * g') = a g * a g' := hinj (by
    simp only
    rw [← ha, map_mul, mul_apply_eq_comp, ha, map_smul, ha, smul_smul, mul_comm])
  have hnorm (g : G) : ‖a g‖ = 1 :=
    LinearIsometry.norm_eq_one_of_apply_eq_smul ⟨ρ g, hρ g⟩ (ha g) (norm_ne_zero_iff.2 hx)
  exact ⟨{ toFun := fun g => { val := a g, property := mem_sphere_zero_iff_norm.2 (hnorm g) }
           map_one' := Subtype.ext h1
           map_mul' := fun g g' => Subtype.ext (hmul g g') }, ha⟩

end Monoid

/-!

## B. Orthonormal bases of common eigenvectors

-/

section CommGroup

variable {G V : Type*} [CommGroup G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- Every subspace preserved by a norm-preserving representation of a commutative group on a
finite-dimensional complex inner product space is spanned by an orthonormal set of common
eigenvectors. -/
lemma exists_orthonormal_span_eq_forall_exists_apply_eq_smul (ρ : Representation ℂ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (W : Submodule ℂ V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    ∃ s : Set V, Orthonormal ℂ ((↑) : s → V) ∧ Submodule.span ℂ s = W ∧
      ∀ x ∈ s, ∀ g, ∃ a : ℂ, ρ g x = a • x := by
  classical
  induction hn : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  by_cases hW0 : W = ⊥
  · exact ⟨∅, orthonormal_empty ℂ V, by simp [hW0], by simp⟩
  obtain ⟨x, hxW, hx0, hx⟩ := Module.End.exists_mem_ne_zero_forall_exists_apply_eq_smul_of_commute
    (fun g => ρ g) (fun g g' => (Commute.all g g').map ρ) W hW hW0
  obtain ⟨u, huW, hu1, hu'⟩ : ∃ u ∈ W, inner ℂ u u = 1 ∧ ∀ g, ∃ a : ℂ, ρ g u = a • u := by
    refine ⟨((‖x‖ : ℂ)⁻¹) • x, W.smul_mem _ hxW, ?_, fun g => (hx g).imp fun a ha => ?_⟩
    · rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
      simp
    · rw [map_smul, ha, smul_comm]
  have hW' (g : G) : ∀ y ∈ (ℂ ∙ u)ᗮ ⊓ W, ρ g y ∈ (ℂ ∙ u)ᗮ ⊓ W := by
    rintro y ⟨hy, hyW⟩
    refine ⟨?_, hW g y hyW⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
    obtain ⟨b, hb⟩ := hu' g⁻¹
    have h := LinearIsometry.inner_map_map (⟨ρ g, hρ g⟩ : V →ₗᵢ[ℂ] V) (ρ g⁻¹ u) y
    simp only [LinearIsometry.coe_mk] at h
    rw [ρ.self_inv_apply, hb, inner_smul_left, hy, mul_zero] at h
    exact h
  have hlt : (ℂ ∙ u)ᗮ ⊓ W < W := by
    refine lt_of_le_of_ne inf_le_right fun h => ?_
    have hmem : u ∈ (ℂ ∙ u)ᗮ ⊓ W := by rw [h]; exact huW
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem.1
    rw [hu1] at h0
    exact one_ne_zero h0
  obtain ⟨s, hs, hspan, heig⟩ :=
    ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) _ hW' rfl
  have horth (w : V) (hw : w ∈ s) : inner ℂ u w = 0 := by
    have hw' : w ∈ (ℂ ∙ u)ᗮ ⊓ W := hspan ▸ Submodule.subset_span hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw'.1
  have hus (w : V) (hw : w ∈ s) : u ≠ w := by
    rintro rfl
    rw [horth u hw] at hu1
    exact zero_ne_one hu1
  refine ⟨insert u s, ?_, ?_, ?_⟩
  · rw [orthonormal_subtype_iff_ite] at hs ⊢
    rintro v (rfl | hv) w (rfl | hw)
    · rw [hu1]
      simp
    · rw [horth w hw]
      simp [hus w hw]
    · rw [inner_eq_zero_symm.1 (horth v hv)]
      simp [(hus v hv).symm]
    · exact hs v hv w hw
  · rw [Submodule.span_insert, hspan]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (Submodule.span_singleton_le_iff_mem u W |>.2 huW)
  · rintro v (rfl | hv)
    · exact hu'
    · exact heig v hv

/-- A norm-preserving representation of a commutative group on a finite-dimensional complex inner
product space has an orthonormal basis of common eigenvectors. -/
lemma exists_orthonormalBasis_forall_exists_apply_eq_smul (ρ : Representation ℂ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ i g, ∃ a : ℂ, ρ g (b i) = a • b i := by
  obtain ⟨s, hs, hspan, heig⟩ := exists_orthonormal_span_eq_forall_exists_apply_eq_smul ρ hρ ⊤
    (fun _ _ _ => Submodule.mem_top)
  have : Fintype s := hs.linearIndependent.setFinite.fintype
  let b := OrthonormalBasis.mk hs (by rw [Subtype.range_coe, hspan])
  refine ⟨b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b.toBasis).symm),
    fun i g => ?_⟩
  rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
  exact heig _ (Subtype.coe_prop _) g

end CommGroup

end Representation
