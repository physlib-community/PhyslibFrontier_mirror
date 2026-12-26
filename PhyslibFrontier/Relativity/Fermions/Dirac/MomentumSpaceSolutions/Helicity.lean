/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.Basic
public import PhyslibFrontier.Relativity.LorentzAlgebra.DiracRepresentation
public import PhyslibFrontier.Relativity.LorentzAlgebra.HasHelicity
/-!

# The helicity of massless Dirac fermions

## i. Overview

For a massless particle the Pauli–Lubanski vector measures the helicity: on a state of helicity
`h` it is `h` times the four-momentum. Write `ρ(W^μ)` for the linear map
`lorentzAlgebra.diracRepresentation (lorentzAlgebra.pauliLubanski p μ)`, the component `μ` of the
Pauli–Lubanski vector at the four-momentum `p` acting on Dirac spinors. Physlib's generators are
real. In the physicists' convention the generators carry a factor of the imaginary unit `I`, so
the Pauli–Lubanski vector is `I ρ(W^μ)`.

Take a massless particle of nonzero energy `E` moving along the z axis, with four-momentum
`p = masslessMomentum c E 2`, where `c` is the speed of light. The solutions of the massless Dirac
equation at `p` form `momentumSpaceSolutions c 0 p`. On every such solution `u` we find
`I ρ(W^μ) u = (1 / 2) p^μ γ⁵ u`, with `γ⁵` the chirality `gamma5`. This combines the results on
left-handed and dual right-handed Weyl spinors in
`PhyslibFrontier/Relativity/LorentzAlgebra/LeftHandedWeylRepresentation.lean` and
`PhyslibFrontier/Relativity/LorentzAlgebra/DualRightHandedWeylRepresentation.lean`.

So the helicity of a massless Dirac fermion is half its chirality. A nonzero solution `u` has a
definite helicity, in the sense of `lorentzAlgebra.HasHelicity`, exactly when it has a definite
chirality. The left-handed solutions, with `γ⁵ u = -u`, have helicity `-1 / 2`. The right-handed
solutions, with `γ⁵ u = u`, have helicity `1 / 2`. The same splitting follows from the massless
little group, in the lemma
`Fermion.Dirac.coe_littleGroupRep_masslessMomentum_apply_of_gamma5_apply_eq`.

The same holds at every four-momentum `p` on the positive-energy massless shell. Such a `p` is
`Λ • q`, with `q` the reference momentum along the z axis and `Λ` the Lorentz transformation of an
`SL(2, ℂ)` matrix `A`. The Pauli–Lubanski vector is covariant
(`lorentzAlgebra.diracRepresentation_pauliLubanski_toLorentzGroup_smul`), and
`Fermion.Dirac.rep A` commutes with `γ⁵`. So `I ρ(W^μ) u = (1 / 2) p^μ γ⁵ u` carries over from `q`
to `p`.

A massless Weyl fermion is a Dirac spinor of one chirality. A left-handed spinor `ψ` solves the
left-handed Weyl equation at `p` when the Dirac spinor `⟨ψ, 0⟩` solves the massless Dirac
equation at `p`. Likewise a dual right-handed spinor `χ` solves the right-handed Weyl equation
when `⟨0, χ⟩` does. Taking the two parts of the Dirac result, `ψ` has helicity `-1 / 2` and `χ`
has helicity `1 / 2`, at every massless `p`. Conversely, a nonzero left-handed spinor of definite
helicity at `p` solves the left-handed Weyl equation, and its helicity is `-1 / 2`. The same holds
for dual right-handed spinors, with helicity `1 / 2`. These converses use that helicity is Lorentz
invariant, which reduces them to the z axis.

## ii. Key results

- `Fermion.Dirac.I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem` : on the
  massless solutions along the z axis, `I ρ(W^μ)` is `1 / 2` times the four-momentum times `γ⁵`.
- `Fermion.Dirac.hasHelicity_diracRepresentation_masslessMomentum_iff` : a nonzero massless
  solution along the z axis has a definite helicity exactly when it has a definite chirality, and
  its helicity is then half its chirality.
- `Fermion.Dirac.I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero` : at every
  massless four-momentum, `I ρ(W^μ)` is `1 / 2` times the four-momentum times `γ⁵`.
- `Fermion.Dirac.hasHelicity_diracRepresentation_iff_of_mem_massShell_zero` : the same helicity
  and chirality statement at every massless four-momentum.
- `Fermion.Dirac.hasHelicity_leftHandedWeylRepresentation_iff` : a nonzero left-handed spinor has a
  definite helicity exactly when it solves the left-handed Weyl equation, and its helicity is then
  `-1 / 2`.
- `Fermion.Dirac.hasHelicity_dualRightHandedWeylRepresentation_iff` : the same for dual
  right-handed spinors, with helicity `1 / 2`.

## iii. Table of contents

- A. The Pauli–Lubanski vector on massless solutions
- B. Helicity and chirality
- C. Every massless four-momentum
- D. Massless Weyl fermions

## iv. References

* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massless fields, subsection
  Helicity representations (for massless particles `W^μ = λ P^μ`, with the helicity `λ`).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Helicity_representations>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Weyl equation, subsection Helicity (a left-handed massless spinor has
  helicity `-1 / 2`, a right-handed one `1 / 2`).
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]
* Wikipedia contributors, Gamma matrices, section Weyl (chiral) basis (`γ⁵` is `-1` on the
  left-handed part and `1` on the right-handed part).
  <https://en.wikipedia.org/wiki/Gamma_matrices#Weyl_(chiral)_basis>.
  [ref: wikipedia_gamma_matrices]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Fermion

namespace Dirac

open Matrix Complex lorentzAlgebra

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The Pauli–Lubanski vector on massless solutions

-/

/-- For a massless Dirac fermion moving along the z axis, the Pauli–Lubanski vector is half the
four-momentum times the chirality `gamma5`. The spinor `u` is a solution of the massless Dirac
equation at nonzero energy `E`. -/
lemma I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem (hE : E ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 (Lorentz.Vector.masslessMomentum c E 2)) :
    I • diracRepresentation (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ) u =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • gamma5 u := by
  obtain ⟨ψ, χ⟩ := u
  obtain ⟨h0, h1⟩ : ψ.val 0 = 0 ∧ χ.val 1 = 0 :=
    (mem_momentumSpaceSolutions_masslessMomentum_iff hE).mp hu
  have hl : I • (leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ) *ᵥ ψ.val) =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • (-ψ).val := by
    rw [LeftHandedWeyl.eq_val_one_smul_basis_one_of_val_zero_eq_zero h0, LeftHandedWeyl.val_neg,
      LeftHandedWeyl.val_smul]
    refine (hasHelicity_iff.mp
      (hasHelicity_leftHandedWeylRepresentation_masslessMomentum_basis_one.smul _) μ).trans ?_
    push_cast
    module
  have hr : I • (dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ) *ᵥ χ.val) =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • χ.val := by
    rw [DualRightHandedWeyl.eq_val_zero_smul_basis_zero_of_val_one_eq_zero h1,
      DualRightHandedWeyl.val_smul]
    refine (hasHelicity_iff.mp
      (hasHelicity_dualRightHandedWeylRepresentation_masslessMomentum_basis_zero.smul _) μ).trans ?_
    push_cast
    module
  rw [diracRepresentation_apply_mk, gamma5_apply_mk, smul_mk, smul_mk]
  exact congrArg₂ Dirac.mk (congrArg LeftHandedWeyl.mk hl) (congrArg DualRightHandedWeyl.mk hr)

/-!

## B. Helicity and chirality

-/

/-- Definite helicity is definite chirality, wherever the Pauli–Lubanski vector is half the
four-momentum times the chirality `gamma5`. The four-momentum `p` has nonzero time component. A
nonzero Dirac spinor `u` then has helicity `h` in exactly two cases. Either `h = -1 / 2` and `u` is
left-handed, or `h = 1 / 2` and `u` is right-handed. -/
lemma hasHelicity_diracRepresentation_iff_of_apply_eq
    {p : Lorentz.Vector 3} (hp : p (Sum.inl 0) ≠ 0) {u : Dirac} (hu0 : u ≠ 0)
    (hW : ∀ μ, I • diracRepresentation (pauliLubanski p μ) u =
      ((1 / 2) * p μ : ℂ) • gamma5 u) (h : ℝ) :
    HasHelicity diracRepresentation p u h ↔
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) := by
  simp only [hasHelicity_iff, Module.End.smul_def, hW]
  constructor
  · intro H
    have hp' : (p (Sum.inl 0) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
    have h5 : gamma5 u = ((2 * h : ℝ) : ℂ) • u := by
      have h' := congrArg ((2 / (p (Sum.inl 0) : ℂ)) • ·) (H (Sum.inl 0))
      simp only [smul_smul] at h'
      rwa [show 2 / (p (Sum.inl 0) : ℂ) * (1 / 2 * p (Sum.inl 0)) = 1 by field_simp, one_smul,
        show 2 / (p (Sum.inl 0) : ℂ) * (h * p (Sum.inl 0)) = ((2 * h : ℝ) : ℂ) by
          push_cast; field_simp] at h'
    rcases eq_one_or_eq_neg_one_of_gamma5_apply_eq_smul hu0 h5 with h2 | h2
    · have h3 : 2 * h = 1 := by exact_mod_cast h2
      exact Or.inr ⟨by linarith, by rw [h5, h2, one_smul]⟩
    · have h3 : 2 * h = -1 := by exact_mod_cast h2
      exact Or.inl ⟨by linarith, by rw [h5, h2, neg_one_smul]⟩
  · rintro (⟨rfl, h5⟩ | ⟨rfl, h5⟩) μ <;> rw [h5] <;> push_cast <;> module

/-- A massless Dirac fermion moving along the z axis has a definite helicity exactly when it has a
definite chirality. The particle has nonzero energy `E`. A nonzero solution `u` of the massless
Dirac equation has helicity `h` in exactly two cases. Either `h = -1 / 2` and `u` is left-handed, or
`h = 1 / 2` and `u` is right-handed. -/
lemma hasHelicity_diracRepresentation_masslessMomentum_iff (hE : E ≠ 0) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 (Lorentz.Vector.masslessMomentum c E 2)) (hu0 : u ≠ 0)
    (h : ℝ) :
    HasHelicity diracRepresentation (Lorentz.Vector.masslessMomentum c E 2) u h ↔
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) :=
  hasHelicity_diracRepresentation_iff_of_apply_eq
    (by rw [Lorentz.Vector.masslessMomentum_apply_inl]; exact div_ne_zero hE c.val_pos.ne') hu0
    (fun μ => I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem hE μ hu) h

/-!

## C. Every massless four-momentum

-/

/-- For a massless Dirac fermion of any massless four-momentum `p`, the Pauli–Lubanski vector is
half the four-momentum times the chirality `gamma5`. The spinor `u` is a solution of the massless
Dirac equation at `p`. -/
lemma I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) (μ : Fin 1 ⊕ Fin 3) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 p) :
    I • diracRepresentation (pauliLubanski p μ) u = ((1 / 2) * p μ : ℂ) • gamma5 u := by
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨u, rfl⟩ : ∃ u', u = rep A u' :=
    ⟨rep A⁻¹ u, (Representation.self_inv_apply rep A u).symm⟩
  rw [rep_apply_mem_momentumSpaceSolutions_iff] at hu
  have key (ν : Fin 1 ⊕ Fin 3) :=
    I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem one_ne_zero ν hu
  rw [← mul_apply_eq_comp gamma5, ← rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp,
    diracRepresentation_pauliLubanski_toLorentzGroup_smul, LinearMap.sum_apply,
    Lorentz.Vector.smul_eq_sum, ofReal_sum, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply,
    smul_comm I ((Lorentz.SL2C.toLorentzGroup A).1 μ ν), ← (rep A).map_smul, key,
    (rep A).map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- At every massless four-momentum `p`, a massless Dirac fermion has a definite helicity exactly
when it has a definite chirality. A nonzero solution `u` of the massless Dirac equation has
helicity `h` in exactly two cases. Either `h = -1 / 2` and `u` is left-handed, or `h = 1 / 2` and
`u` is right-handed. -/
lemma hasHelicity_diracRepresentation_iff_of_mem_massShell_zero
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 p) (hu0 : u ≠ 0) (h : ℝ) :
    HasHelicity diracRepresentation p u h ↔
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) :=
  hasHelicity_diracRepresentation_iff_of_apply_eq
    (Lorentz.Vector.timeComponent_pos_of_mem_massShell hp).ne' hu0
    (fun μ => I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero hp μ hu) h

/-!

## D. Massless Weyl fermions

-/

/-- A massless left-handed Weyl fermion has helicity `-1 / 2` at every massless four-momentum `p`.
The left-handed Weyl equation for the spinor `ψ` is the massless Dirac equation for the Dirac
spinor `⟨ψ, 0⟩`. -/
lemma hasHelicity_leftHandedWeylRepresentation_of_mem {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c 0) {ψ : LeftHandedWeyl}
    (hψ : ⟨ψ, 0⟩ ∈ momentumSpaceSolutions c 0 p) :
    HasHelicity leftHandedWeylRepresentation p ψ.val (-(1 / 2)) := by
  refine hasHelicity_iff.mpr fun μ => ?_
  have h := congrArg (fun u : Dirac => u.left.val)
    (I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero hp μ hψ)
  simp only [diracRepresentation_apply_mk, gamma5_apply_mk, smul_mk, LeftHandedWeyl.val_smul,
    LeftHandedWeyl.val_neg] at h
  rw [smul_eq_mulVec, h]
  push_cast
  module

/-- A massless dual right-handed Weyl fermion has helicity `1 / 2` at every massless four-momentum
`p`. The right-handed Weyl equation for the spinor `χ` is the massless Dirac equation for the Dirac
spinor `⟨0, χ⟩`. -/
lemma hasHelicity_dualRightHandedWeylRepresentation_of_mem {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c 0) {χ : DualRightHandedWeyl}
    (hχ : ⟨0, χ⟩ ∈ momentumSpaceSolutions c 0 p) :
    HasHelicity dualRightHandedWeylRepresentation p χ.val (1 / 2) := by
  refine hasHelicity_iff.mpr fun μ => ?_
  have h := congrArg (fun u : Dirac => u.dualRight.val)
    (I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero hp μ hχ)
  simp only [diracRepresentation_apply_mk, gamma5_apply_mk, smul_mk,
    DualRightHandedWeyl.val_smul] at h
  rw [smul_eq_mulVec, h]
  push_cast
  module

/-- At every massless four-momentum `p`, the left-handed spinors of definite helicity are exactly
the solutions of the left-handed Weyl equation, and their helicity is `-1 / 2`. The left-handed
Weyl equation for the spinor `ψ` is the massless Dirac equation for the Dirac spinor `⟨ψ, 0⟩`. -/
lemma hasHelicity_leftHandedWeylRepresentation_iff
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) {ψ : LeftHandedWeyl}
    (hψ : ψ ≠ 0) (h : ℝ) :
    HasHelicity leftHandedWeylRepresentation p ψ.val h ↔
      h = -(1 / 2) ∧ ⟨ψ, 0⟩ ∈ momentumSpaceSolutions c 0 p := by
  refine ⟨fun H => ?_, fun ⟨hh, hψp⟩ => hh ▸
    hasHelicity_leftHandedWeylRepresentation_of_mem hp hψp⟩
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨ψ, rfl⟩ : ∃ ψ', ψ = LeftHandedWeyl.rep A ψ' :=
    ⟨LeftHandedWeyl.rep A⁻¹ ψ, (Representation.self_inv_apply _ A ψ).symm⟩
  rw [hasHelicity_leftHandedWeylRepresentation_toLorentzGroup_smul_iff,
    hasHelicity_leftHandedWeylRepresentation_masslessMomentum_iff one_ne_zero
      (fun h0 => hψ (by rw [h0, map_zero]))] at H
  refine ⟨H.1, ?_⟩
  rw [← map_zero (DualRightHandedWeyl.rep A), ← rep_apply_mk,
    rep_apply_mem_momentumSpaceSolutions_iff,
    mem_momentumSpaceSolutions_masslessMomentum_iff one_ne_zero]
  exact ⟨LeftHandedWeyl.mem_span_basis_one_iff.mp H.2, congrFun DualRightHandedWeyl.val_zero 1⟩

/-- At every massless four-momentum `p`, the dual right-handed spinors of definite helicity are
exactly the solutions of the right-handed Weyl equation, and their helicity is `1 / 2`. The
right-handed Weyl equation for the spinor `χ` is the massless Dirac equation for the Dirac spinor
`⟨0, χ⟩`. -/
lemma hasHelicity_dualRightHandedWeylRepresentation_iff
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) {χ : DualRightHandedWeyl}
    (hχ : χ ≠ 0) (h : ℝ) :
    HasHelicity dualRightHandedWeylRepresentation p χ.val h ↔
      h = 1 / 2 ∧ ⟨0, χ⟩ ∈ momentumSpaceSolutions c 0 p := by
  refine ⟨fun H => ?_, fun ⟨hh, hχp⟩ => hh ▸
    hasHelicity_dualRightHandedWeylRepresentation_of_mem hp hχp⟩
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨χ, rfl⟩ : ∃ χ', χ = DualRightHandedWeyl.rep A χ' :=
    ⟨DualRightHandedWeyl.rep A⁻¹ χ, (Representation.self_inv_apply _ A χ).symm⟩
  rw [hasHelicity_dualRightHandedWeylRepresentation_toLorentzGroup_smul_iff,
    hasHelicity_dualRightHandedWeylRepresentation_masslessMomentum_iff one_ne_zero
      (fun h0 => hχ (by rw [h0, map_zero]))] at H
  refine ⟨H.1, ?_⟩
  rw [← map_zero (LeftHandedWeyl.rep A), ← rep_apply_mk,
    rep_apply_mem_momentumSpaceSolutions_iff,
    mem_momentumSpaceSolutions_masslessMomentum_iff one_ne_zero]
  exact ⟨congrFun LeftHandedWeyl.val_zero 0, DualRightHandedWeyl.mem_span_basis_zero_iff.mp H.2⟩

end Dirac

end Fermion
