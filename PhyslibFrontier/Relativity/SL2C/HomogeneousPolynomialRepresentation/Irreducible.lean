/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.Basic
/-!

# Irreducibility of the spin `n / 2` representations

## i. Overview

A massive particle of spin `j` has `2 j + 1` spin states at rest. They carry the spin `j = n / 2`
representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` of `SU(2)`, the lifted
rotations. In this module we show that this representation is irreducible under rotations: a
subspace of states kept by every rotation is either zero or everything. So the `2 j + 1` spin states
form a single multiplet, and no smaller set of them is closed under rotations.

The proof has two steps.

- A subspace kept by the rotations about the z axis contains the projection of each of its states
  onto each spin component along the z axis. So a nonzero such subspace contains a state of
  definite spin component.
- The rotation by `π / 2` about the y axis sends this state to a superposition with a nonzero
  amplitude on the spin component `j`. So the subspace contains the state of spin component `j`.
  The same rotation sends that state to a superposition of all the spin components. So the
  subspace contains every state of definite spin component, and hence every state.

Only the rotations about the y and z axes are used. So the result also holds for `SU(2)` and for
all of `SL(2, ℂ)`.

## ii. Key results

- `Lorentz.SL2C.repr_smul_homogeneousSubmoduleFinTwoBasis_mem_of_forall_rotationAxis_two` : a
  subspace kept by the rotations about the z axis contains the projections onto the spin
  components.
- `eq_bot_or_eq_top_of_forall_homogeneousPolynomialRepresentation_rotationAxis_apply_mem` : the
  only subspaces kept by the rotations about the y and z axes are zero and everything (in the
  namespace `Lorentz.SL2C`).
- the `SU(2)` version, in the namespace `Lorentz.SL2C`:
  `eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_homogeneousPolynomialRepresentation_apply_mem`
- `Lorentz.SL2C.isIrreducible_homogeneousPolynomialRepresentation` : the representation of
  `SL(2, ℂ)` is irreducible.

## iii. Table of contents

- A. Projections onto the spin components
- B. Irreducibility under rotations

## iv. References

* Wikipedia, Representation theory of SU(2), section Weights and the structure of the
  representation, for the spin components as weights and the irreducibility of the spin `j`
  representation, there argued with the Lie algebra rather than with finite rotations.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Weights_and_the_structure_of_the_representation>.
  [ref: wikipedia_representation_theory_of_su2]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups MvPolynomial

/-!

## A. Projections onto the spin components

-/

/-- A subspace of states kept by every rotation about the z axis contains the projection of each
of its states onto each spin component along the z axis. The coordinates are those in the basis of
monomials. The proof removes the spin components one at a time. The rotation by `π / (l - k)`
changes the relative sign of the components with indices `k` and `l`. -/
lemma repr_smul_homogeneousSubmoduleFinTwoBasis_mem_of_forall_rotationAxis_two (n : ℕ)
    (W : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ n))
    (hW : ∀ θ : ℝ, ∀ f ∈ W, homogeneousPolynomialRepresentation n (rotationAxis 2 θ) f ∈ W)
    {f : homogeneousSubmodule (Fin 2) ℂ n} (hf : f ∈ W) (l : Fin (n + 1)) :
    (homogeneousSubmoduleFinTwoBasis ℂ n).repr f l • homogeneousSubmoduleFinTwoBasis ℂ n l ∈ W := by
  set b := homogeneousSubmoduleFinTwoBasis ℂ n
  induction h : (b.repr f).support.card using Nat.strong_induction_on generalizing f with
  | _ N ih =>
  by_cases hk : ∃ k, k ≠ l ∧ b.repr f k ≠ 0
  · obtain ⟨k, hkl, hk⟩ := hk
    set θ : ℝ := Real.pi / (l - k)
    set p : ℂ := Complex.exp (((2 * k - n) * θ / 2 : ℝ) * Complex.I)
    set g := homogeneousPolynomialRepresentation n (rotationAxis 2 θ) f - p • f
    have hg : g ∈ W := W.sub_mem (hW θ f hf) (W.smul_mem p hf)
    have hgj : ∀ j, b.repr g j =
        (Complex.exp (((2 * j - n) * θ / 2 : ℝ) * Complex.I) - p) * b.repr f j := by
      intro j
      simp only [g, b, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_rotationAxis_two]
      ring
    have hsub : (b.repr g).support ⊂ (b.repr f).support := by
      refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨k, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, hgj] at hj
        exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hj)
      · exact Finsupp.mem_support_iff.2 hk
      · rw [Finsupp.mem_support_iff, hgj, sub_self, zero_mul, not_not]
    have hgl := ih _ (h ▸ Finset.card_lt_card hsub) hg rfl
    have hgl' : b.repr g l = (-2 * p) * b.repr f l := by
      simp only [g, b, θ, p, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        homogeneousSubmoduleFinTwoBasis_repr_rotationAxis_two_pi_div n hkl f]
      ring
    have hp : (-2 * p) ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    rw [hgl', mul_smul] at hgl
    exact (W.smul_mem_iff hp).1 hgl
  · push Not at hk
    have hf' : f = b.repr f l • b l := by
      conv_lhs => rw [← b.sum_repr f]
      exact Finset.sum_eq_single l (fun j _ hjl => by rw [hk j hjl, zero_smul])
        (fun hl => absurd (Finset.mem_univ l) hl)
    rw [← hf']
    exact hf

/-!

## B. Irreducibility under rotations

-/

/-- The spin `n / 2` representation is irreducible under rotations. A subspace of states kept by
every rotation about the y axis and about the z axis is either zero or everything. The proof finds
a state of definite spin component along the z axis in the subspace. The rotation by `π / 2` about
the y axis then gives every spin component. -/
lemma eq_bot_or_eq_top_of_forall_homogeneousPolynomialRepresentation_rotationAxis_apply_mem
    (n : ℕ) (W : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ n))
    (h1 : ∀ θ : ℝ, ∀ f ∈ W, homogeneousPolynomialRepresentation n (rotationAxis 1 θ) f ∈ W)
    (h2 : ∀ θ : ℝ, ∀ f ∈ W, homogeneousPolynomialRepresentation n (rotationAxis 2 θ) f ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine (eq_or_ne W ⊥).imp_right fun hW => ?_
  have hb : ∀ {f}, f ∈ W → ∀ l, (homogeneousSubmoduleFinTwoBasis ℂ n).repr f l ≠ 0 →
      homogeneousSubmoduleFinTwoBasis ℂ n l ∈ W := fun hf l hl =>
    (W.smul_mem_iff hl).1 (repr_smul_homogeneousSubmoduleFinTwoBasis_mem_of_forall_rotationAxis_two
      n W h2 hf l)
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨k, hk⟩ : ∃ k, (homogeneousSubmoduleFinTwoBasis ℂ n).repr f k ≠ 0 := by
    by_contra! h
    exact hf0 ((homogeneousSubmoduleFinTwoBasis ℂ n).ext_elem fun k => by simp [h k])
  have hcos : Real.cos (Real.pi / 2 / 2) ≠ 0 := by
    rw [div_div, show (2 * 2 : ℝ) = 4 by norm_num, Real.cos_pi_div_four]
    positivity
  have hsin : Real.sin (Real.pi / 2 / 2) ≠ 0 := by
    rw [div_div, show (2 * 2 : ℝ) = 4 by norm_num, Real.sin_pi_div_four]
    positivity
  have h0 : homogeneousSubmoduleFinTwoBasis ℂ n 0 ∈ W := by
    refine hb (h1 (Real.pi / 2) _ (hb hf k hk)) 0 ?_
    rw [homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply_zero,
      coe_rotationAxis_one]
    simp [hcos, hsin, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [eq_top_iff, ← (homogeneousSubmoduleFinTwoBasis ℂ n).span_eq, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  refine hb (h1 (Real.pi / 2) _ h0) l ?_
  rw [homogeneousPolynomialRepresentation_homogeneousSubmoduleFinTwoBasis_zero,
    Module.Basis.repr_sum_self, coe_rotationAxis_one]
  simp [hcos, hsin, -Complex.ofReal_cos, -Complex.ofReal_sin,
    (Nat.choose_pos (Nat.lt_succ_iff.1 l.2)).ne']

/-- The spin `n / 2` representation is irreducible under `SU(2)`, the lifted rotations. A
subspace of states kept by every `SU(2)` matrix is either zero or everything. So the `n + 1`
states of a particle of spin `n / 2` at rest cannot be split into smaller sets closed under
rotations. -/
lemma
    eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_homogeneousPolynomialRepresentation_apply_mem
    (n : ℕ) (W : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ n))
    (h : ∀ A : SL(2, ℂ), A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → ∀ f ∈ W,
      homogeneousPolynomialRepresentation n A f ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  eq_bot_or_eq_top_of_forall_homogeneousPolynomialRepresentation_rotationAxis_apply_mem n W
    (fun θ => h _ (rotationAxis_mem_specialUnitaryGroup 1 θ))
    (fun θ => h _ (rotationAxis_mem_specialUnitaryGroup 2 θ))

/-- The spin `n / 2` representation of `SL(2, ℂ)` is irreducible. -/
lemma isIrreducible_homogeneousPolynomialRepresentation (n : ℕ) :
    (homogeneousPolynomialRepresentation n).IsIrreducible := by
  have : Nontrivial (homogeneousSubmodule (Fin 2) ℂ n) :=
    nontrivial_of_ne _ _ ((homogeneousSubmoduleFinTwoBasis ℂ n).ne_zero 0)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => ?_ }
  refine (eq_bot_or_eq_top_of_forall_homogeneousPolynomialRepresentation_rotationAxis_apply_mem n
    W.toSubmodule (fun θ f hf => W.apply_mem_toSubmodule _ hf)
    (fun θ f hf => W.apply_mem_toSubmodule _ hf)).imp (fun h => ?_) fun h => ?_ <;>
    exact Subrepresentation.toSubmodule_injective h

end SL2C

end Lorentz
