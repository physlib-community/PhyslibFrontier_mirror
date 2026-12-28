/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.SL2C.CayleyKlein
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
/-!

# Left-handed Weyl spinors under rotations and massless little groups

## i. Overview

Physlib's `Fermion.LeftHandedWeyl` is the two-dimensional space of left-handed Weyl spinors. The
group `SL(2, ℂ)` acts on it by `Fermion.LeftHandedWeyl.rep`, and Physlib proves this action
irreducible. Here we prove the stronger statement that the rotations alone act irreducibly. The
rotations lift to the matrices of `SL(2, ℂ)` that are unitary, which form `SU(2)`. Restricted to
them, the left-handed Weyl spinors are the two spin states of a particle of spin one-half: no
subspace other than zero and the whole space is mapped to itself by every rotation.

Two rotations by the angle `π` suffice. Both are Physlib's Cayley–Klein elements
`Lorentz.SL2C.cayleyKlein`. The one about the z axis, `cayleyKlein I 0`, is `!![I, 0; 0, -I]`. It
multiplies the spin-up and spin-down states by different phases, so an invariant subspace
containing a nonzero spinor contains one of these states. The one about the y axis,
`cayleyKlein 0 (-1)`, is `!![0, 1; -1, 0]`, which is Physlib's spinor metric `Fermion.metricRaw`.
It exchanges spin up and spin down, so the subspace contains both.

This is used for the spin of a massive particle: the little group of its rest momentum in
`SL(2, ℂ)` is `SU(2)`.

A massless particle behaves differently. Take a massless particle of nonzero energy `E` moving
along the z axis, with four-momentum `masslessMomentum c E 2`, where `c` is the speed of light.
Its little group in `SL(2, ℂ)` consists of the matrices `!![star w, 0; z, w]`. Here `w` is the
helicity phase (`Lorentz.Vector.helicityPhase`), a complex number of modulus one. The entry `z` is
any complex number. The second column of such a matrix is `w` times the spin-down spinor `basis 1`.
So every little-group element multiplies `basis 1` by its helicity phase. The null rotations,
`w = 1`, leave it unchanged. The lifted rotation by the angle `θ` about the direction of motion
has `w = exp(I θ / 2)`. Here `I` is the imaginary unit. A state of helicity `λ` picks up the
phase `exp(-I λ θ)` under this rotation. So `basis 1` has helicity `-1 / 2`. This is the
helicity of a left-handed massless fermion, such as a neutrino. The multiples of `basis 1` carry
the helicity representation `Lorentz.Vector.helicityRepresentation` for the integer `n = 1`. This
representation multiplies by `w ^ n` and has helicity `-n / 2`.

The spin-up spinor `basis 0` has no definite helicity: a null rotation by `z` sends it to
`basis 0 + z • basis 1`. So the line of `basis 1` is the only subspace other than zero and the
whole space that the massless little group maps to itself. A massless left-handed spinor field
therefore describes a particle of the single helicity `-1 / 2`.

## ii. Key results

- `Fermion.LeftHandedWeyl.val_smul` : the components of a multiple of a spinor.
- `Fermion.LeftHandedWeyl.val_neg` : the components of the negative of a spinor.
- `Fermion.LeftHandedWeyl.neg_mk` : the negative of the spinor with given components.
- `Fermion.LeftHandedWeyl.mk_eq_zero_iff` : a spinor is zero exactly when its components are.
- `Fermion.LeftHandedWeyl.eq_basis_zero_add_basis_one` : every spinor is a combination of spin up
  and spin down.
- `Fermion.LeftHandedWeyl.eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero` : a spinor with both
  components zero is zero.
- `Fermion.LeftHandedWeyl.mem_span_basis_one_iff` : the multiples of the spin-down spinor are the
  spinors with zero spin-up component.
- `Fermion.LeftHandedWeyl.rep_cayleyKlein_I_zero_apply_basis_zero` and `_one` : the rotation by
  `π` about the z axis multiplies spin up by `I` and spin down by `-I`.
- `Fermion.LeftHandedWeyl.rep_cayleyKlein_zero_neg_one_apply_basis_zero` and `_one` : the rotation
  by `π` about the y axis exchanges spin up and spin down, up to sign.
- `Fermion.LeftHandedWeyl.eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem` : a
  subspace of left-handed Weyl spinors mapped to itself by every rotation is zero or everything.
- `Fermion.LeftHandedWeyl.rep_apply_basis_one_eq_helicityPhase_smul` : the massless little group
  multiplies the spin-down spinor by the helicity phase.
- `Fermion.LeftHandedWeyl.rep_apply_smul_basis_one_eq_helicityRepresentation_smul` : the line of
  the spin-down spinor carries the helicity representation for `n = 1`, helicity `-1 / 2`.
- `Fermion.LeftHandedWeyl.rep_nullRotation_apply_basis_zero` and
  `Fermion.LeftHandedWeyl.rep_nullRotation_apply_sub_self` : the null rotations move the spin-up
  spinor along the spin-down one.
- `Fermion.LeftHandedWeyl.eq_bot_or_eq_span_basis_one_or_eq_top_of_forall_rep_apply_mem` : the
  line of the spin-down spinor is the only subspace other than zero and everything that the
  massless little group maps to itself.

## iii. Table of contents

- A. Spin-up and spin-down components
- B. Rotations by `π`
- C. Irreducibility under rotations
- D. The massless little group and helicity

## iv. References

* H. Weyl, Elektron und Gravitation. I, Z. Phys. 56 (1929), 330–352, section I, § 1,
  two-component relativistic wave equation for massless spin-1/2 fermions.
  <https://doi.org/10.1007/BF01339504>. [ref: weyl_1929]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Weyl equation, subsection Helicity (the left-handed Weyl equation
  `(E + σ⃗·p⃗) χ = 0` makes the spin antiparallel to the momentum, helicity `-1 / 2`).
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]

-/

@[expose] public section

namespace Fermion

namespace LeftHandedWeyl

open MatrixGroups Complex Lorentz.SL2C

/-!

## A. Spin-up and spin-down components

-/

/-- The components of the sum of two left-handed Weyl spinors are the sums of their
components. -/
@[simp]
lemma val_add (ψ φ : LeftHandedWeyl) : (ψ + φ).val = ψ.val + φ.val := rfl

/-- The components of a complex multiple of a left-handed Weyl spinor are that multiple of its
components. -/
@[simp]
lemma val_smul (a : ℂ) (ψ : LeftHandedWeyl) : (a • ψ).val = a • ψ.val := rfl

/-- The components of the zero left-handed Weyl spinor are zero. -/
@[simp]
lemma val_zero : (0 : LeftHandedWeyl).val = 0 := rfl

/-- The components of the negative of a left-handed Weyl spinor are the negatives of its
components. -/
@[simp]
lemma val_neg (ψ : LeftHandedWeyl) : (-ψ).val = -ψ.val := rfl

/-- A complex multiple `a` of the left-handed Weyl spinor with components `v` has components
`a • v`. -/
@[simp]
lemma smul_mk (a : ℂ) (v : Fin 2 → ℂ) : a • (⟨v⟩ : LeftHandedWeyl) = ⟨a • v⟩ := rfl

/-- The negative of the left-handed Weyl spinor with components `v` has components `-v`. -/
@[simp]
lemma neg_mk (v : Fin 2 → ℂ) : -(⟨v⟩ : LeftHandedWeyl) = ⟨-v⟩ := rfl

/-- The left-handed Weyl spinor with components `v` is zero exactly when `v` is zero. -/
@[simp]
lemma mk_eq_zero_iff (v : Fin 2 → ℂ) : (⟨v⟩ : LeftHandedWeyl) = 0 ↔ v = 0 :=
  (toFin2ℂEquiv.map_eq_zero_iff (x := ⟨v⟩)).symm

/-- Every left-handed Weyl spinor is its spin-up component times the spin-up spinor `basis 0`
plus its spin-down component times the spin-down spinor `basis 1`. -/
lemma eq_basis_zero_add_basis_one (ψ : LeftHandedWeyl) :
    ψ = ψ.1 0 • basis 0 + ψ.1 1 • basis 1 := by
  simpa [Fin.sum_univ_two] using eq_sum_basis ψ

/-- A left-handed Weyl spinor with zero spin-up component is its spin-down component times the
spin-down spinor `basis 1`. -/
lemma eq_val_one_smul_basis_one_of_val_zero_eq_zero {ψ : LeftHandedWeyl} (h : ψ.1 0 = 0) :
    ψ = ψ.1 1 • basis 1 := by
  simpa [h] using eq_basis_zero_add_basis_one ψ

/-- A left-handed Weyl spinor whose spin-up and spin-down components are both zero is zero. -/
lemma eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero {ψ : LeftHandedWeyl} (h0 : ψ.1 0 = 0)
    (h1 : ψ.1 1 = 0) : ψ = 0 := by
  rw [eq_val_one_smul_basis_one_of_val_zero_eq_zero h0, h1, zero_smul]

/-- A left-handed Weyl spinor is a multiple of the spin-down spinor `basis 1` exactly when its
spin-up component is zero. -/
lemma mem_span_basis_one_iff {ψ : LeftHandedWeyl} :
    ψ ∈ Submodule.span ℂ {basis 1} ↔ ψ.1 0 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    simp [basis_val]
  · rw [eq_val_one_smul_basis_one_of_val_zero_eq_zero h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A subspace of left-handed Weyl spinors containing both the spin-up and the spin-down spinor
is the whole space. -/
lemma eq_top_of_basis_zero_mem_of_basis_one_mem (P : Submodule ℂ LeftHandedWeyl)
    (h0 : basis 0 ∈ P) (h1 : basis 1 ∈ P) : P = ⊤ :=
  Submodule.eq_top_iff'.mpr fun φ => (eq_basis_zero_add_basis_one φ).symm ▸
    P.add_mem (P.smul_mem _ h0) (P.smul_mem _ h1)

/-- A subspace of left-handed Weyl spinors whose spinors all have zero spin-up component is zero
or the line of the spin-down spinor `basis 1`. -/
lemma eq_bot_or_eq_span_basis_one_of_forall_val_zero_eq_zero (P : Submodule ℂ LeftHandedWeyl)
    (h : ∀ ψ ∈ P, ψ.1 0 = 0) : P = ⊥ ∨ P = Submodule.span ℂ {basis 1} := by
  refine (eq_or_ne P ⊥).imp_right fun hP => ?_
  obtain ⟨ψ, hψP, hψ0⟩ := (Submodule.ne_bot_iff P).mp hP
  have h1 : ψ.1 1 ≠ 0 := fun h1 =>
    hψ0 (eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero (h ψ hψP) h1)
  have hb : basis 1 ∈ P :=
    (P.smul_mem_iff h1).mp (eq_val_one_smul_basis_one_of_val_zero_eq_zero (h ψ hψP) ▸ hψP)
  exact le_antisymm (fun φ hφ => mem_span_basis_one_iff.mpr (h φ hφ))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)

/-!

## B. Rotations by `π`

-/

/-- The lift `cayleyKlein I 0` of the rotation by `π` about the z axis multiplies the spin-up
basis spinor by the phase `I`. -/
lemma rep_cayleyKlein_I_zero_apply_basis_zero :
    rep (cayleyKlein I 0 (by simp)) (basis 0) = I • basis 0 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-- The lift `cayleyKlein I 0` of the rotation by `π` about the z axis multiplies the spin-down
basis spinor by the phase `-I`. -/
lemma rep_cayleyKlein_I_zero_apply_basis_one :
    rep (cayleyKlein I 0 (by simp)) (basis 1) = (-I) • basis 1 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-- The lift `cayleyKlein 0 (-1)` of the rotation by `π` about the y axis turns the spin-up basis
spinor into minus the spin-down one. -/
lemma rep_cayleyKlein_zero_neg_one_apply_basis_zero :
    rep (cayleyKlein 0 (-1) (by simp)) (basis 0) = -basis 1 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-- The lift `cayleyKlein 0 (-1)` of the rotation by `π` about the y axis turns the spin-down
basis spinor into the spin-up one. -/
lemma rep_cayleyKlein_zero_neg_one_apply_basis_one :
    rep (cayleyKlein 0 (-1) (by simp)) (basis 1) = basis 0 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-!

## C. Irreducibility under rotations

-/

/-- A subspace of left-handed Weyl spinors that every rotation maps to itself is zero or the
whole space. Here the rotations act through the `SL(2, ℂ)` matrices lying in `SU(2)`, so the
spinors are the two spin states of a particle of spin one-half. -/
lemma eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem
    (P : Submodule ℂ LeftHandedWeyl)
    (h : ∀ M : SL(2,ℂ), M.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → ∀ ψ ∈ P, rep M ψ ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  refine (eq_or_ne P ⊥).imp_right fun hP => ?_
  obtain ⟨ψ, hψP, hψ⟩ := (Submodule.ne_bot_iff P).mp hP
  have hR (a b : ℂ) (hab : normSq a + normSq b = 1) : ∀ φ ∈ P, rep (cayleyKlein a b hab) φ ∈ P :=
    h _ (cayleyKlein_mem_specialUnitaryGroup a b hab)
  have hsum := eq_basis_zero_add_basis_one ψ
  have hz : ψ - I • rep (cayleyKlein I 0 (by simp)) ψ = (2 * ψ.1 0) • basis 0 ∧
      ψ + I • rep (cayleyKlein I 0 (by simp)) ψ = (2 * ψ.1 1) • basis 1 := by
    constructor <;>
    · conv_lhs => rw [hsum]
      simp only [map_add, map_smul, rep_cayleyKlein_I_zero_apply_basis_zero,
        rep_cayleyKlein_I_zero_apply_basis_one]
      match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring
  obtain ⟨i, hi⟩ : ∃ i, ψ.1 i ≠ 0 := by
    by_contra! h0
    exact hψ (eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero (h0 0) (h0 1))
  have hb : basis 0 ∈ P ∧ basis 1 ∈ P := by
    fin_cases i
    · have h0 : basis 0 ∈ P := (P.smul_mem_iff (by simpa using hi)).mp
        (hz.1 ▸ P.sub_mem hψP (P.smul_mem I (hR _ _ _ ψ hψP)))
      exact ⟨h0, by
        simpa [rep_cayleyKlein_zero_neg_one_apply_basis_zero] using hR 0 (-1) (by simp) _ h0⟩
    · have h1 : basis 1 ∈ P := (P.smul_mem_iff (by simpa using hi)).mp
        (hz.2 ▸ P.add_mem hψP (P.smul_mem I (hR _ _ _ ψ hψP)))
      exact ⟨by
        simpa [rep_cayleyKlein_zero_neg_one_apply_basis_one] using hR 0 (-1) (by simp) _ h1, h1⟩
  exact eq_top_of_basis_zero_mem_of_basis_one_mem P hb.1 hb.2

/-!

## D. The massless little group and helicity

-/

open Lorentz.Vector LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. Every element of its little group in `SL(2, ℂ)` multiplies the spin-down spinor
`basis 1` by its helicity phase. The little-group element is a matrix `!![star w, 0; z, w]`. Here
`w` is its helicity phase, a complex number of modulus one. The entry `z` is any complex number.
The second column of the matrix is `w` times `basis 1`. -/
lemma rep_apply_basis_one_eq_helicityPhase_smul (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    rep A (basis 1) = (helicityPhase c hE A : ℂ) • basis 1 := by
  have h := ((mem_comap_stabilizer_masslessMomentum_iff hE A.1).mp A.2).1
  rw [rep_apply_basis, Fin.sum_univ_two, h, zero_smul, zero_add, helicityPhase_apply]

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The multiples of the spin-down spinor `basis 1` carry the helicity representation of its
little group for the integer one. This representation multiplies by the helicity phase itself. A
little-group element acts on the amplitude `v` of `v • basis 1` as in that representation. So
these are states of helicity `-1 / 2`. The lifted rotation by the angle `θ` about the direction of
motion multiplies them by `exp(I θ / 2)`. Here `I` is the imaginary unit. -/
lemma rep_apply_smul_basis_one_eq_helicityRepresentation_smul (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    rep A (v • basis 1) = helicityRepresentation c hE 1 A v • basis 1 := by
  rw [map_smul, rep_apply_basis_one_eq_helicityPhase_smul, helicityRepresentation_apply, zpow_one,
    smul_smul, mul_comm]

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The null rotation by a complex number `z` is in its little group. It sends the spin-up
spinor `basis 0` to `basis 0 + z • basis 1`. So the spin-up spinor has no definite helicity. -/
lemma rep_nullRotation_apply_basis_zero (hE : E ≠ 0) (z : ℂ) :
    rep (nullRotation c hE z) (basis 0) = basis 0 + z • basis 1 := by
  simp [rep_apply_basis, Fin.sum_univ_two]

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The null rotation by a complex number `z` is in its little group. It moves a left-handed
Weyl spinor along the spin-down spinor `basis 1`. The change is `z` times the spin-up component
times `basis 1`. -/
lemma rep_nullRotation_apply_sub_self (hE : E ≠ 0) (z : ℂ) (ψ : LeftHandedWeyl) :
    rep (nullRotation c hE z) ψ - ψ = (z * ψ.1 0) • basis 1 := by
  conv_lhs => rw [eq_basis_zero_add_basis_one ψ]
  rw [map_add, map_smul, map_smul, rep_nullRotation_apply_basis_zero,
    rep_apply_basis_one_eq_helicityPhase_smul hE, helicityPhase_nullRotation, Circle.coe_one,
    one_smul]
  module

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. A subspace of left-handed Weyl spinors that every element of its little group in
`SL(2, ℂ)` maps to itself is zero, the line of the spin-down spinor `basis 1`, or everything. A
spinor with a spin-up component is moved by the null rotation by one along `basis 1`. So such a
subspace contains both basis spinors. -/
lemma eq_bot_or_eq_span_basis_one_or_eq_top_of_forall_rep_apply_mem (hE : E ≠ 0)
    (P : Submodule ℂ LeftHandedWeyl)
    (h : ∀ A ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup, ∀ ψ ∈ P, rep A ψ ∈ P) :
    P = ⊥ ∨ P = Submodule.span ℂ {basis 1} ∨ P = ⊤ := by
  by_cases hP : ∀ ψ ∈ P, ψ.1 0 = 0
  · exact (eq_bot_or_eq_span_basis_one_of_forall_val_zero_eq_zero P hP).imp_right Or.inl
  push Not at hP
  obtain ⟨ψ, hψP, hψ⟩ := hP
  have hb1 : basis 1 ∈ P := (P.smul_mem_iff (by rwa [one_mul])).mp
    (rep_nullRotation_apply_sub_self hE 1 ψ ▸ P.sub_mem (h _ (nullRotation c hE 1).2 ψ hψP) hψP)
  have h0 : ψ - ψ.1 1 • basis 1 = ψ.1 0 • basis 0 := by
    nth_rw 1 [eq_basis_zero_add_basis_one ψ]
    rw [add_sub_cancel_right]
  exact Or.inr (Or.inr (eq_top_of_basis_zero_mem_of_basis_one_mem P
    ((P.smul_mem_iff hψ).mp (h0 ▸ P.sub_mem hψP (P.smul_mem (ψ.1 1) hb1))) hb1))

end LeftHandedWeyl

end Fermion
