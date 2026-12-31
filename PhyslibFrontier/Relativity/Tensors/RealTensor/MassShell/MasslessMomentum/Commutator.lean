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
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Eigenspace.Commute
public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Eigenvector
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
/-!

# The commutator subgroup of the lifted massless little group

## i. Overview

For a massless particle moving along the z axis, the lifted little group contains axial
rotations and null rotations. The latter play the role of translations in the transverse plane.
The null rotations form the commutator subgroup. In particular, they act trivially in every
scalar representation, even without continuity. For complex scalars, continuity on the axial
rotations alone guarantees unitarity. In finite dimensions an irreducible complex representation
with trivial null rotations has dimension one.

The null rotations also act trivially in every finite-dimensional unitary representation, with no
continuity assumed. Conjugation by the axial rotations turns the parameter of a null rotation
in the complex plane. A nontrivial action of the null rotations would therefore need infinitely
many orthogonal polarization states. So the continuous-spin representations, where the null
rotations act nontrivially, must be infinite-dimensional.

## ii. Key results

- `Lorentz.Vector.ker_helicityPhase_eq_commutator` : the kernel of the helicity phase is the
  commutator subgroup.
- `Lorentz.Vector.norm_representation_apply_of_continuous_axialRotation` : a scalar action
  continuous on axial rotations preserves the modulus of every amplitude.
- `Lorentz.Vector.finrank_eq_one_of_isIrreducible_of_forall_nullRotation_eq_one` : the dimension
  in the finite-dimensional irreducible case with trivial null rotations is one over the complex
  numbers.
- `Lorentz.Vector.exists_pos_le_finrank_forall_pow_mul_eq` : in finite dimensions, the
  eigenvalues of a common eigenvector of the null rotations repeat under some power of every
  axial rotation.
- `Lorentz.Vector.representation_nullRotation_eq_one_of_norm_apply_eq` : the null rotations act
  trivially in every finite-dimensional unitary representation.
- `Lorentz.Vector.finrank_eq_one_of_isIrreducible_of_norm_apply_eq` : every finite-dimensional
  irreducible unitary representation has dimension one.

## iii. Table of contents

- A. The commutator subgroup
- B. Representations with commuting actions
- C. Finite-dimensional unitary representations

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

/-!

## C. Finite-dimensional unitary representations

-/

/-- Applying the inverse of an axial rotation to a common eigenvector of the null rotations
multiplies the null-rotation parameter of its eigenvalues by the square of the phase of the axial
rotation. -/
lemma representation_nullRotation_representation_axialRotation_inv_apply {𝕜 V : Type*}
    [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V] (hE : E ≠ 0)
    (D : Representation 𝕜 ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    {x : V} {χ : ℂ → 𝕜} (hx : ∀ z, D (nullRotation c hE z) x = χ z • x) (w : Circle) (z : ℂ) :
    D (nullRotation c hE z) (D (axialRotation c hE w)⁻¹ x) =
      χ ((w : ℂ) ^ 2 * z) • D (axialRotation c hE w)⁻¹ x := by
  have hc : nullRotation c hE z * (axialRotation c hE w)⁻¹ =
      (axialRotation c hE w)⁻¹ * nullRotation c hE ((w : ℂ) ^ 2 * z) := by
    rw [← axialRotation_mul_nullRotation_mul_inv]
    group
  rw [← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp, hx, map_smul]

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- In a finite-dimensional unitary representation of the lifted massless little group, the
eigenvalues of a common eigenvector of the null rotations are unchanged when the null-rotation
parameter is multiplied by the square of the phase of an axial rotation, raised to some power at
most the dimension. -/
lemma exists_pos_le_finrank_forall_pow_mul_eq (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖) {x : V} (hx0 : x ≠ 0) {χ : ℂ → ℂ}
    (hx : ∀ z, D (nullRotation c hE z) x = χ z • x) (w : Circle) :
    ∃ k, 0 < k ∧ k ≤ Module.finrank ℂ V ∧ ∀ z, χ ((w : ℂ) ^ (2 * k) * z) = χ z := by
  by_contra hne
  push Not at hne
  have hw (i : ℕ) : (w : ℂ) ^ (2 * i) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero w)
  have hne0 (A) : D A x ≠ 0 := by
    rw [← norm_ne_zero_iff, hD]
    exact norm_ne_zero_iff.2 hx0
  have key (i j : Fin (Module.finrank ℂ V + 1)) (hij : i < j) :
      inner ℂ (D (axialRotation c hE (w ^ (i : ℕ)))⁻¹ x)
        (D (axialRotation c hE (w ^ (j : ℕ)))⁻¹ x) = 0 := by
    have hij' : (i : ℕ) < j := hij
    obtain ⟨z₀, hz₀⟩ := hne ((j : ℕ) - i) (by omega) (by omega)
    refine LinearIsometry.inner_eq_zero_of_apply_eq_smul_of_ne
      ⟨D (nullRotation c hE (((w : ℂ) ^ (2 * (i : ℕ)))⁻¹ * z₀)), hD _⟩
      (representation_nullRotation_representation_axialRotation_inv_apply hE D hx _ _)
      (representation_nullRotation_representation_axialRotation_inv_apply hE D hx _ _)
      (hne0 _) ?_
    rw [Circle.coe_pow, Circle.coe_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ),
      mul_comm (j : ℕ), mul_inv_cancel_left₀ (hw i),
      show 2 * (j : ℕ) = 2 * ((j : ℕ) - i) + 2 * i by omega, pow_add, mul_assoc,
      mul_inv_cancel_left₀ (hw i)]
    exact fun h => hz₀ h.symm
  have hv : LinearIndependent ℂ fun j : Fin (Module.finrank ℂ V + 1) =>
      D (axialRotation c hE (w ^ (j : ℕ)))⁻¹ x := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun j => hne0 _) fun i j hij => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact inner_eq_zero_symm.1 (key j i h)
  have := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- In a finite-dimensional unitary representation of the lifted massless little group, the null
rotations leave every common eigenvector of theirs unchanged. -/
lemma representation_nullRotation_apply_eq_self_of_forall_exists_eq_smul (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖) {x : V} (hx : x ≠ 0)
    (h : ∀ z : ℂ, ∃ a : ℂ, D (nullRotation c hE z) x = a • x) (z : ℂ) :
    D (nullRotation c hE z) x = x := by
  let n : Multiplicative ℂ →* (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup :=
    { toFun := fun z => nullRotation c hE z.toAdd
      map_one' := nullRotation_zero hE
      map_mul' := fun a b => nullRotation_add hE _ _ }
  obtain ⟨f, hf⟩ := Representation.exists_monoidHom_circle_forall_apply_eq_smul (D.comp n)
    (fun _ => hD _) hx fun z => h z.toAdd
  set χ : ℂ → ℂ := fun z => (f (Multiplicative.ofAdd z) : ℂ)
  have hχ (z : ℂ) : D (nullRotation c hE z) x = χ z • x := hf (Multiplicative.ofAdd z)
  have h0 : χ 0 = 1 := by simp [χ]
  have hmul (z₁ z₂ : ℂ) : χ (z₁ + z₂) = χ z₁ * χ z₂ := by simp [χ, ofAdd_add]
  set N := Module.finrank ℂ V
  have hroot (w : Circle) (z : ℂ) : χ ((w : ℂ) ^ (2 * N.factorial) * z) = χ z := by
    obtain ⟨k, hk, hkN, hkz⟩ := exists_pos_le_finrank_forall_pow_mul_eq hE D hD hx hχ w
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hk hkN
    have hiter (m : ℕ) (z : ℂ) : χ ((w : ℂ) ^ (2 * k * m) * z) = χ z := by
      induction m generalizing z with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, pow_add, mul_comm (_ ^ (2 * k * m)), mul_assoc, hkz, ih]
    rw [hm, ← mul_assoc, hiter]
  have hneg (z : ℂ) : χ (-z) = χ z := by
    have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    have h := hroot (Circle.exp (Real.pi / (2 * N.factorial))) z
    rwa [Circle.coe_exp, ← Complex.exp_natCast_mul,
      show ((2 * N.factorial : ℕ) : ℂ) * (((Real.pi / (2 * N.factorial) : ℝ) : ℂ) * Complex.I) =
        Real.pi * Complex.I by push_cast; field_simp,
      Complex.exp_pi_mul_I, neg_one_mul] at h
  have hsq (z : ℂ) : χ z * χ z = 1 := by
    rw [← h0, ← add_neg_cancel z, hmul, hneg]
  rw [hχ, show χ z = 1 by rw [← add_halves z, hmul, hsq], one_smul]

/-- In a finite-dimensional unitary representation of the lifted massless little group, the null
rotations act trivially. -/
lemma representation_nullRotation_eq_one_of_norm_apply_eq (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖) (z : ℂ) : D (nullRotation c hE z) = 1 := by
  let F : Submodule ℂ V := ⨅ z, LinearMap.ker (D (nullRotation c hE z) - 1)
  have hF (x : V) : x ∈ F ↔ ∀ z, D (nullRotation c hE z) x = x := by
    simp [F, Submodule.mem_iInf, sub_eq_zero]
  suffices hFtop : Fᗮ = ⊥ by
    rw [Submodule.orthogonal_eq_bot_iff] at hFtop
    refine LinearMap.ext fun x => ?_
    rw [one_apply_eq_self]
    exact (hF x).1 (hFtop ▸ Submodule.mem_top) z
  by_contra hne
  have hinv (z : ℂ) (y : V) (hy : y ∈ Fᗮ) : D (nullRotation c hE z) y ∈ Fᗮ := by
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro x hx
    have h := LinearIsometry.inner_map_map ⟨D (nullRotation c hE z), hD _⟩ x y
    simp only [LinearIsometry.coe_mk] at h
    rw [← (hF x).1 hx z, h]
    exact hy x hx
  have hcomm (z₁ z₂ : ℂ) : Commute (D (nullRotation c hE z₁)) (D (nullRotation c hE z₂)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← nullRotation_add, ← nullRotation_add,
      add_comm]
  obtain ⟨y, hyF, hy0, hy⟩ := Module.End.exists_mem_ne_zero_forall_exists_apply_eq_smul_of_commute
    (fun z => D (nullRotation c hE z)) hcomm Fᗮ hinv hne
  have hyF' : y ∈ F := (hF y).2
    (representation_nullRotation_apply_eq_self_of_forall_exists_eq_smul hE D hD hy0 hy)
  exact hy0 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hyF y hyF'))

/-- A finite-dimensional irreducible unitary representation of the lifted massless little group
has just one polarization state up to scaling. -/
lemma finrank_eq_one_of_isIrreducible_of_norm_apply_eq (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hirr : D.IsIrreducible) (hD : ∀ A v, ‖D A v‖ = ‖v‖) : Module.finrank ℂ V = 1 :=
  finrank_eq_one_of_isIrreducible_of_forall_nullRotation_eq_one hE D hirr
    (representation_nullRotation_eq_one_of_norm_apply_eq hE D hD)

end FiniteDimensional

end Vector

end Lorentz
