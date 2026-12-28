/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Weyl.DualRightHanded
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
/-!

# Dual right-handed Weyl spinors under massless little groups

## i. Overview

Physlib's `Fermion.DualRightHandedWeyl` is the two-dimensional space of dual right-handed Weyl
spinors. An `SL(2, ℂ)` matrix `A` acts on it by `(A⁻¹)ᴴ`, Physlib's
`Fermion.DualRightHandedWeyl.rep`. This is how `A` acts on the right-handed part of a Dirac spinor
in the chiral basis (`Fermion.Dirac.rep_toMatrix`).

Take a massless particle of nonzero energy `E` moving along the z axis, with four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` consists
of the matrices `A = !![star w, 0; z, w]`. Here `w` is the helicity phase
(`Lorentz.Vector.helicityPhase`), a complex number of modulus one. The entry `z` is any complex
number. Then `(A⁻¹)ᴴ` is
`!![star w, -star z; 0, w]`. Its first column is `star w` times the spin-up spinor `basis 0`. So
every little-group element multiplies `basis 0` by the complex conjugate of its helicity phase.

The lifted rotation by the angle `θ` about the direction of motion has `w = exp(I θ / 2)`. Here
`I` is the imaginary unit. This rotation multiplies `basis 0` by `exp(-I θ / 2)`. A state of
helicity `λ` picks up the phase `exp(-I λ θ)` under this rotation. So `basis 0` has helicity
`1 / 2`. This is the helicity of a right-handed massless fermion. It is opposite to that of the
left-handed spinor `basis 1` (`Fermion.LeftHandedWeyl.rep_apply_basis_one_eq_helicityPhase_smul`).
The multiples of `basis 0` carry the helicity representation
`Lorentz.Vector.helicityRepresentation` for the integer `n = -1`. This representation multiplies
by `w ^ n` and has helicity `-n / 2`.

The spin-down spinor `basis 1` has no definite helicity: a null rotation by `z` sends it to
`-star z • basis 0 + basis 1`. So the line of `basis 0` is the only subspace other than zero and
the whole space that the massless little group maps to itself. A massless right-handed spinor
field therefore describes a particle of the single helicity `1 / 2`.

## ii. Key results

- `Fermion.DualRightHandedWeyl.val_smul` : the components of a multiple of a spinor.
- `Fermion.DualRightHandedWeyl.mk_eq_zero_iff` : a spinor is zero exactly when its components
  are.
- `Fermion.DualRightHandedWeyl.eq_basis_zero_add_basis_one` : every spinor is a combination of
  spin up and spin down.
- `Fermion.DualRightHandedWeyl.eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero` : a spinor with
  both components zero is zero.
- `Fermion.DualRightHandedWeyl.mem_span_basis_zero_iff` : the multiples of the spin-up spinor are
  the spinors with zero spin-down component.
- `Fermion.DualRightHandedWeyl.rep_apply_basis_zero_eq_star_helicityPhase_smul` : the massless
  little group multiplies the spin-up spinor by the complex conjugate of the helicity phase.
- `Fermion.DualRightHandedWeyl.rep_apply_smul_basis_zero_eq_helicityRepresentation_smul` : the
  line of the spin-up spinor carries the helicity representation for `n = -1`, helicity `1 / 2`.
- `Fermion.DualRightHandedWeyl.rep_nullRotation_apply_basis_one` and
  `Fermion.DualRightHandedWeyl.rep_nullRotation_apply_sub_self` : the null rotations move the
  spin-down spinor along the spin-up one.
- `Fermion.DualRightHandedWeyl.eq_bot_or_eq_span_basis_zero_or_eq_top_of_forall_rep_apply_mem` :
  the line of the spin-up spinor is the only subspace other than zero and everything that the
  massless little group maps to itself.

## iii. Table of contents

- A. Spin-up and spin-down components
- B. The massless little group and helicity

## iv. References

* H. Weyl, Elektron und Gravitation. I, Z. Phys. 56 (1929), 330–352, section I, § 1,
  two-component relativistic wave equation for massless spin-1/2 fermions.
  <https://doi.org/10.1007/BF01339504>. [ref: weyl_1929]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Weyl equation, subsection Helicity (the right-handed Weyl equation
  `(E - σ⃗·p⃗) χ = 0` makes the spin parallel to the momentum, helicity `1 / 2`).
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]

-/

@[expose] public section

namespace Fermion

namespace DualRightHandedWeyl

open MatrixGroups Lorentz.SL2C Lorentz.Vector LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Spin-up and spin-down components

-/

/-- The components of the sum of two dual right-handed Weyl spinors are the sums of their
components. -/
@[simp]
lemma val_add (ψ φ : DualRightHandedWeyl) : (ψ + φ).val = ψ.val + φ.val := rfl

/-- The components of a complex multiple of a dual right-handed Weyl spinor are that multiple of
its components. -/
@[simp]
lemma val_smul (a : ℂ) (ψ : DualRightHandedWeyl) : (a • ψ).val = a • ψ.val := rfl

/-- The components of the zero dual right-handed Weyl spinor are zero. -/
@[simp]
lemma val_zero : (0 : DualRightHandedWeyl).val = 0 := rfl

/-- The components of the negative of a dual right-handed Weyl spinor are the negatives of its
components. -/
@[simp]
lemma val_neg (ψ : DualRightHandedWeyl) : (-ψ).val = -ψ.val := rfl

/-- A complex multiple `a` of the dual right-handed Weyl spinor with components `v` has components
`a • v`. -/
@[simp]
lemma smul_mk (a : ℂ) (v : Fin 2 → ℂ) : a • (⟨v⟩ : DualRightHandedWeyl) = ⟨a • v⟩ := rfl

/-- The negative of the dual right-handed Weyl spinor with components `v` has components `-v`. -/
@[simp]
lemma neg_mk (v : Fin 2 → ℂ) : -(⟨v⟩ : DualRightHandedWeyl) = ⟨-v⟩ := rfl

/-- The dual right-handed Weyl spinor with components `v` is zero exactly when `v` is zero. -/
@[simp]
lemma mk_eq_zero_iff (v : Fin 2 → ℂ) : (⟨v⟩ : DualRightHandedWeyl) = 0 ↔ v = 0 :=
  (toFin2ℂEquiv.map_eq_zero_iff (x := ⟨v⟩)).symm

/-- Every dual right-handed Weyl spinor is its spin-up component times the spin-up spinor
`basis 0` plus its spin-down component times the spin-down spinor `basis 1`. -/
lemma eq_basis_zero_add_basis_one (ψ : DualRightHandedWeyl) :
    ψ = ψ.1 0 • basis 0 + ψ.1 1 • basis 1 := by
  simpa [Fin.sum_univ_two] using eq_sum_basis ψ

/-- A dual right-handed Weyl spinor with zero spin-down component is its spin-up component times
the spin-up spinor `basis 0`. -/
lemma eq_val_zero_smul_basis_zero_of_val_one_eq_zero {ψ : DualRightHandedWeyl} (h : ψ.1 1 = 0) :
    ψ = ψ.1 0 • basis 0 := by
  simpa [h] using eq_basis_zero_add_basis_one ψ

/-- A dual right-handed Weyl spinor whose spin-up and spin-down components are both zero is
zero. -/
lemma eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero {ψ : DualRightHandedWeyl} (h0 : ψ.1 0 = 0)
    (h1 : ψ.1 1 = 0) : ψ = 0 := by
  rw [eq_val_zero_smul_basis_zero_of_val_one_eq_zero h1, h0, zero_smul]

/-- A dual right-handed Weyl spinor is a multiple of the spin-up spinor `basis 0` exactly when its
spin-down component is zero. -/
lemma mem_span_basis_zero_iff {ψ : DualRightHandedWeyl} :
    ψ ∈ Submodule.span ℂ {basis 0} ↔ ψ.1 1 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    simp [basis_val]
  · rw [eq_val_zero_smul_basis_zero_of_val_one_eq_zero h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A subspace of dual right-handed Weyl spinors containing both the spin-up and the spin-down
spinor is the whole space. -/
lemma eq_top_of_basis_zero_mem_of_basis_one_mem (P : Submodule ℂ DualRightHandedWeyl)
    (h0 : basis 0 ∈ P) (h1 : basis 1 ∈ P) : P = ⊤ :=
  Submodule.eq_top_iff'.mpr fun φ => (eq_basis_zero_add_basis_one φ).symm ▸
    P.add_mem (P.smul_mem _ h0) (P.smul_mem _ h1)

/-- A subspace of dual right-handed Weyl spinors whose spinors all have zero spin-down component
is zero or the line of the spin-up spinor `basis 0`. -/
lemma eq_bot_or_eq_span_basis_zero_of_forall_val_one_eq_zero
    (P : Submodule ℂ DualRightHandedWeyl) (h : ∀ ψ ∈ P, ψ.1 1 = 0) :
    P = ⊥ ∨ P = Submodule.span ℂ {basis 0} := by
  refine (eq_or_ne P ⊥).imp_right fun hP => ?_
  obtain ⟨ψ, hψP, hψ0⟩ := (Submodule.ne_bot_iff P).mp hP
  have h0 : ψ.1 0 ≠ 0 := fun h0 =>
    hψ0 (eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero h0 (h ψ hψP))
  have hb : basis 0 ∈ P :=
    (P.smul_mem_iff h0).mp (eq_val_zero_smul_basis_zero_of_val_one_eq_zero (h ψ hψP) ▸ hψP)
  exact le_antisymm (fun φ hφ => mem_span_basis_zero_iff.mpr (h φ hφ))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)

/-!

## B. The massless little group and helicity

-/

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. Every element of its little group in `SL(2, ℂ)` multiplies the spin-up spinor `basis 0`
by the complex conjugate of its helicity phase. The little-group element is a matrix
`!![star w, 0; z, w]`. Here `w` is its helicity phase, a complex number of modulus one. The entry
`z` is any complex number. The element acts by `!![star w, -star z; 0, w]`. The first column of
this matrix is `star w` times `basis 0`. -/
lemma rep_apply_basis_zero_eq_star_helicityPhase_smul (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    rep A (basis 0) = star (helicityPhase c hE A : ℂ) • basis 0 := by
  have h := ((mem_comap_stabilizer_masslessMomentum_iff hE A.1).mp A.2).1
  rw [rep_apply_basis, Fin.sum_univ_two, inverse_coe, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp [h]

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The multiples of the spin-up spinor `basis 0` carry the helicity representation of its
little group for the integer minus one. This representation multiplies by the inverse of the
helicity phase. A little-group element acts on the amplitude `v` of `v • basis 0` as in that
representation. So these are states of helicity `1 / 2`. The lifted rotation by the angle `θ`
about the direction of motion multiplies them by `exp(-I θ / 2)`. Here `I` is the imaginary
unit. -/
lemma rep_apply_smul_basis_zero_eq_helicityRepresentation_smul (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    rep A (v • basis 0) = helicityRepresentation c hE (-1) A v • basis 0 := by
  rw [map_smul, rep_apply_basis_zero_eq_star_helicityPhase_smul, helicityRepresentation_apply,
    zpow_neg_one, ← Circle.coe_inv, Circle.coe_inv_eq_conj, smul_smul, mul_comm, Complex.star_def]

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The null rotation by a complex number `z` is in its little group. It sends the spin-down
spinor `basis 1` to `-star z • basis 0 + basis 1`. So the spin-down spinor has no definite
helicity. -/
lemma rep_nullRotation_apply_basis_one (hE : E ≠ 0) (z : ℂ) :
    rep (nullRotation c hE z) (basis 1) = -star z • basis 0 + basis 1 := by
  rw [rep_apply_basis, Fin.sum_univ_two, inverse_coe, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The null rotation by a complex number `z` is in its little group. It moves a dual
right-handed Weyl spinor along the spin-up spinor `basis 0`. The change is `-star z` times the
spin-down component times `basis 0`. -/
lemma rep_nullRotation_apply_sub_self (hE : E ≠ 0) (z : ℂ) (ψ : DualRightHandedWeyl) :
    rep (nullRotation c hE z) ψ - ψ = (-star z * ψ.1 1) • basis 0 := by
  conv_lhs => rw [eq_basis_zero_add_basis_one ψ]
  rw [map_add, map_smul, map_smul, rep_nullRotation_apply_basis_one,
    rep_apply_basis_zero_eq_star_helicityPhase_smul hE, helicityPhase_nullRotation,
    Circle.coe_one, star_one, one_smul]
  module

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. A subspace of dual right-handed Weyl spinors that every element of its little group in
`SL(2, ℂ)` maps to itself is zero, the line of the spin-up spinor `basis 0`, or everything. A
spinor with a spin-down component is moved by the null rotation by minus one along `basis 0`. So
such a subspace contains both basis spinors. -/
lemma eq_bot_or_eq_span_basis_zero_or_eq_top_of_forall_rep_apply_mem (hE : E ≠ 0)
    (P : Submodule ℂ DualRightHandedWeyl)
    (h : ∀ A ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup, ∀ ψ ∈ P, rep A ψ ∈ P) :
    P = ⊥ ∨ P = Submodule.span ℂ {basis 0} ∨ P = ⊤ := by
  by_cases hP : ∀ ψ ∈ P, ψ.1 1 = 0
  · exact (eq_bot_or_eq_span_basis_zero_of_forall_val_one_eq_zero P hP).imp_right Or.inl
  push Not at hP
  obtain ⟨ψ, hψP, hψ⟩ := hP
  have hb0 : basis 0 ∈ P := (P.smul_mem_iff (by simpa using hψ)).mp
    (rep_nullRotation_apply_sub_self hE (-1) ψ ▸
      P.sub_mem (h _ (nullRotation c hE (-1)).2 ψ hψP) hψP)
  have h1 : ψ - ψ.1 0 • basis 0 = ψ.1 1 • basis 1 := by
    nth_rw 1 [eq_basis_zero_add_basis_one ψ]
    rw [add_sub_cancel_left]
  exact Or.inr (Or.inr (eq_top_of_basis_zero_mem_of_basis_one_mem P hb0
    ((P.smul_mem_iff hψ).mp (h1 ▸ P.sub_mem hψP (P.smul_mem (ψ.1 0) hb0)))))

end DualRightHandedWeyl

end Fermion
