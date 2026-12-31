/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
/-!

# The commutator subgroup of the lifted massless little group

## i. Overview

For a massless particle moving along the z axis, the lifted little group contains axial
rotations and null rotations. The latter play the role of translations in the transverse plane.
The null rotations form the commutator subgroup. In particular, they act trivially in every
scalar representation, even without continuity. For complex scalars, continuity on the axial
rotations alone guarantees unitarity. In finite dimensions an irreducible complex representation
with trivial null rotations has dimension one.

## ii. Key results

- `Lorentz.Vector.ker_helicityPhase_eq_commutator` : the kernel of the helicity phase is the
  commutator subgroup.
- `Lorentz.Vector.norm_representation_apply_of_continuous_axialRotation` : a scalar action
  continuous on axial rotations preserves the modulus of every amplitude.
- `Lorentz.Vector.finrank_eq_one_of_isIrreducible_of_forall_nullRotation_eq_one` : the dimension
  in the finite-dimensional irreducible case with trivial null rotations is one over the complex
  numbers.

## iii. Table of contents

- A. The commutator subgroup
- B. Representations with commuting actions

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the massless little group as the Euclidean group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity and infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The commutator subgroup

-/

open scoped commutatorElement in
/-- Every null rotation is a commutator of an axial rotation and a null rotation. -/
lemma exists_commutator_axialRotation_nullRotation_eq (hE : E ≠ 0) (z : ℂ) :
    ∃ (w : Circle) (y : ℂ), ⁅axialRotation c hE w, nullRotation c hE y⁆ =
      nullRotation c hE z := by
  let w : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
  have hw : (w : ℂ) ^ 2 = -1 := Complex.I_sq
  refine ⟨w, -z / 2, ?_⟩
  rw [commutatorElement_def, axialRotation_mul_nullRotation_mul_inv, hw, ← nullRotation_neg,
    ← nullRotation_add]
  congr 1
  ring

/-- The commutator subgroup of the lifted massless little group consists of the null rotations. -/
lemma ker_helicityPhase_eq_commutator (hE : E ≠ 0) :
    (helicityPhase c hE).ker = commutator _ := by
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker _)
  intro A hA
  obtain ⟨z, rfl⟩ := (helicityPhase_eq_one_iff_exists_nullRotation hE A).1 hA
  obtain ⟨w, y, h⟩ := exists_commutator_axialRotation_nullRotation_eq (c := c) hE z
  rw [← h, commutator_eq_closure]
  exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)

/-!

## B. Representations with commuting actions

-/

/-- A representation of the lifted massless little group has commuting actions exactly when
null rotations act trivially. -/
lemma forall_commute_representation_iff_forall_nullRotation_eq_one {𝕜 V : Type*}
    [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V] (hE : E ≠ 0)
    (D : Representation 𝕜 ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V) :
    (∀ A B, Commute (D A) (D B)) ↔ ∀ z : ℂ, D (nullRotation c hE z) = 1 := by
  constructor
  · intro h z
    obtain ⟨w, y, hw⟩ := exists_commutator_axialRotation_nullRotation_eq (c := c) hE z
    rw [← hw, commutatorElement_def, map_mul, map_mul, map_mul, (h _ _).eq,
      mul_assoc (D (nullRotation c hE y)),
      ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · intro h A B
    rw [representation_apply_eq_representation_axialRotation_helicityPhase hE D h A,
      representation_apply_eq_representation_axialRotation_helicityPhase hE D h B]
    exact ((Commute.all _ _).map (axialRotation c hE)).map D

/-- Null rotations act trivially in every scalar representation of the lifted massless
little group. -/
lemma representation_nullRotation_eq_one {𝕜 : Type*} [CommSemiring 𝕜] (hE : E ≠ 0)
    (D : Representation 𝕜 ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) 𝕜) (z : ℂ) :
    D (nullRotation c hE z) = 1 := by
  refine (forall_commute_representation_iff_forall_nullRotation_eq_one hE D).1 ?_ z
  intro A B
  show D A * D B = D B * D A
  ext
  simp only [mul_apply_eq_comp]
  have h (f : Module.End 𝕜 𝕜) (a : 𝕜) : f a = a * f 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h (D A), h (D B) (D A 1), mul_comm]

/-- A complex scalar action of the lifted massless little group continuous on axial rotations
is unitary. -/
lemma norm_representation_apply_of_continuous_axialRotation (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (hD : Continuous fun w => D (axialRotation c hE w) 1)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) : ‖D A v‖ = ‖v‖ := by
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hD.norm.continuousOn
  set B := axialRotation c hE w
  have hmax (C) : ‖D C 1‖ ≤ ‖D B 1‖ := by
    rw [representation_apply_eq_representation_axialRotation_helicityPhase hE D
      (representation_nullRotation_eq_one hE D) C]
    exact hw (Set.mem_univ _)
  have hpos : 0 < ‖D B 1‖ := by
    exact lt_of_lt_of_le zero_lt_one (show 1 ≤ ‖D B 1‖ by simpa using hmax 1)
  have hle (C) (a : ℂ) : ‖D C a‖ ≤ ‖a‖ := by
    have h := hmax (C * B)
    rw [map_mul, mul_apply_eq_comp, show D C (D B 1) = D B 1 * D C 1 by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one], norm_mul] at h
    have hc : ‖D C 1‖ ≤ 1 := (mul_le_mul_iff_right₀ hpos).1 (by rwa [mul_one])
    calc
      ‖D C a‖ = ‖a * D C 1‖ := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      _ ≤ ‖a‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hc
  exact le_antisymm (hle A v) (by simpa only [D.inv_self_apply] using hle A⁻¹ (D A v))

/-- A finite-dimensional irreducible complex representation of the lifted massless little
group with trivial null rotations has just one polarization state up to scaling. -/
lemma finrank_eq_one_of_isIrreducible_of_forall_nullRotation_eq_one {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hirr : D.IsIrreducible) (hnull : ∀ z : ℂ, D (nullRotation c hE z) = 1) :
    Module.finrank ℂ V = 1 := by
  have h : (D.comp (axialRotation c hE)).comp (helicityPhase c hE) = D := by
    exact MonoidHom.ext fun A =>
      (representation_apply_eq_representation_axialRotation_helicityPhase hE D hnull A).symm
  have : Representation.IsIrreducible (D.comp (axialRotation c hE)) :=
    (Representation.isIrreducible_comp_iff_of_surjective _ (helicityPhase_surjective hE)).1
      (h.symm ▸ hirr)
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
    (D.comp (axialRotation c hE))

end Vector

end Lorentz
