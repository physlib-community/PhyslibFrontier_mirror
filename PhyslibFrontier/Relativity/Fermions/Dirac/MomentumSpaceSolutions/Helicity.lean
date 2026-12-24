/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.Basic
public import PhyslibFrontier.Relativity.LorentzAlgebra.DiracRepresentation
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
definite helicity `h` when `I ρ(W^μ) u = h p^μ u` for every `μ`. This happens exactly when `u` has
a definite chirality. The left-handed solutions, with `γ⁵ u = -u`, have helicity `-1 / 2`. The
right-handed solutions, with `γ⁵ u = u`, have helicity `1 / 2`. The same splitting follows from
the massless little group, in the lemma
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
- `Fermion.Dirac.forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_apply_eq` :
  where `I ρ(W^μ)` is half the four-momentum times `γ⁵`, definite helicity is definite chirality.
- `Fermion.Dirac.forall_I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_eq_iff` :
  a nonzero massless solution has a definite helicity exactly when it has a definite chirality,
  and its helicity is then half its chirality.
- `Fermion.Dirac.I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero` : at every
  massless four-momentum, `I ρ(W^μ)` is `1 / 2` times the four-momentum times `γ⁵`.
- The same helicity and chirality statement at every massless four-momentum, for all components
  `μ` at once, is the lemma below.
`Fermion.Dirac.forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_mem_massShell_zero`
- `Fermion.Dirac.I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_of_mem` : a solution
  of the left-handed Weyl equation has helicity `-1 / 2` at every massless four-momentum.
- `Fermion.Dirac.I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_of_mem` : a
  solution of the right-handed Weyl equation has helicity `1 / 2`.
- `Fermion.Dirac.forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_eq_iff` : a
  nonzero left-handed spinor has a definite helicity exactly when it solves the left-handed Weyl
  equation, and its helicity is then `-1 / 2`.
- `Fermion.Dirac.forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_eq_iff` :
  the same for dual right-handed spinors, with helicity `1 / 2`.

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

/-- On massless Dirac fermions the Pauli–Lubanski vector is half the four-momentum times the
chirality. Take a massless particle of nonzero energy `E` moving along the z axis, with
four-momentum `p = masslessMomentum c E 2`, where `c` is the speed of light. Let `u` be a solution
of the massless Dirac equation at `p`. Write `ρ(W^μ)` for the linear map of the component `μ` of
the Pauli–Lubanski vector on Dirac spinors, and `I` for the imaginary unit. Then
`I ρ(W^μ) u = (1 / 2) p^μ γ⁵ u` for every `μ`, with `γ⁵` the chirality `gamma5`. The left-handed
part of `u` has helicity `-1 / 2` and its right-handed part has helicity `1 / 2`. -/
lemma I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem (hE : E ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 (Lorentz.Vector.masslessMomentum c E 2)) :
    (I • diracRepresentation (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ)) u =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • gamma5 u := by
  obtain ⟨ψ, χ⟩ := u
  obtain ⟨h0, h1⟩ : ψ.val 0 = 0 ∧ χ.val 1 = 0 :=
    (mem_momentumSpaceSolutions_masslessMomentum_iff hE).mp hu
  have hl : I • (leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ) *ᵥ ψ.val) =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • (-ψ).val := by
    rw [LeftHandedWeyl.eq_val_one_smul_basis_one_of_val_zero_eq_zero h0, LeftHandedWeyl.val_neg,
      LeftHandedWeyl.val_smul, ← smul_mulVec, mulVec_smul,
      I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_one,
      ← Complex.coe_smul]
    match_scalars
    ring
  have hr : I • (dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ) *ᵥ χ.val) =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • χ.val := by
    rw [DualRightHandedWeyl.eq_val_zero_smul_basis_zero_of_val_one_eq_zero h1,
      DualRightHandedWeyl.val_smul, ← smul_mulVec, mulVec_smul,
      I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_zero,
      ← Complex.coe_smul]
    match_scalars
    ring
  rw [LinearMap.smul_apply, diracRepresentation_apply_mk, gamma5_apply_mk, smul_mk, smul_mk]
  exact congrArg₂ Dirac.mk (congrArg LeftHandedWeyl.mk hl) (congrArg DualRightHandedWeyl.mk hr)

/-!

## B. Helicity and chirality

-/

/-- Definite helicity is definite chirality, wherever the Pauli–Lubanski vector is half the
four-momentum times the chirality. Let `p` be a four-momentum with nonzero time component, and `u`
a nonzero Dirac spinor. Write `ρ(W^μ)` for the linear map of the component `μ` of the
Pauli–Lubanski vector at `p` on Dirac spinors, and `I` for the imaginary unit. Suppose
`I ρ(W^μ) u = (1 / 2) p^μ γ⁵ u` for every `μ`, with `γ⁵` the chirality `gamma5`. Let `h` be a real
number. Then `I ρ(W^μ) u = h p^μ u` for every `μ` exactly in two cases. Either `h = -1 / 2` and `u`
is left-handed, `γ⁵ u = -u`. Or `h = 1 / 2` and `u` is right-handed, `γ⁵ u = u`. -/
lemma forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_apply_eq
    {p : Lorentz.Vector 3} (hp : p (Sum.inl 0) ≠ 0) {u : Dirac} (hu0 : u ≠ 0)
    (hW : ∀ μ, (I • diracRepresentation (pauliLubanski p μ)) u =
      ((1 / 2) * p μ : ℂ) • gamma5 u) (h : ℝ) :
    (∀ μ, (I • diracRepresentation (pauliLubanski p μ)) u = (h * p μ : ℂ) • u) ↔
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) := by
  simp only [hW]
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
    · obtain rfl : h = 1 / 2 := by
        have : 2 * h = 1 := by exact_mod_cast h2
        linarith
      exact Or.inr ⟨rfl, by rw [h5, h2, one_smul]⟩
    · obtain rfl : h = -(1 / 2) := by
        have : 2 * h = -1 := by exact_mod_cast h2
        linarith
      exact Or.inl ⟨rfl, by rw [h5, h2, neg_one_smul]⟩
  · rintro (⟨rfl, h5⟩ | ⟨rfl, h5⟩) μ
    · rw [h5, smul_neg, ← neg_smul]
      congr 1
      push_cast
      ring
    · rw [h5]
      congr 1
      push_cast
      ring

/-- A massless Dirac fermion has a definite helicity exactly when it has a definite chirality.
Take a massless particle of nonzero energy `E` moving along the z axis, with four-momentum
`p = masslessMomentum c E 2`, where `c` is the speed of light. Let `u` be a nonzero solution of the
massless Dirac equation at `p`, and `h` a real number. Write `ρ(W^μ)` for the linear map of the
component `μ` of the Pauli–Lubanski vector on Dirac spinors, and `I` for the imaginary unit. Then
`I ρ(W^μ) u = h p^μ u` for every `μ` exactly in two cases. Either `h = -1 / 2` and `u` is
left-handed, `γ⁵ u = -u`. Or `h = 1 / 2` and `u` is right-handed, `γ⁵ u = u`. Here `γ⁵` is the
chirality `gamma5`. -/
lemma forall_I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_eq_iff
    (hE : E ≠ 0) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 (Lorentz.Vector.masslessMomentum c E 2)) (hu0 : u ≠ 0)
    (h : ℝ) :
    (∀ μ, (I • diracRepresentation (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ)) u =
      (h * Lorentz.Vector.masslessMomentum c E 2 μ : ℂ) • u) ↔
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) :=
  forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_apply_eq
    (by rw [Lorentz.Vector.masslessMomentum_apply_inl]; exact div_ne_zero hE c.val_pos.ne') hu0
    (fun μ => I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem hE μ hu) h

/-!

## C. Every massless four-momentum

-/

/-- On massless Dirac fermions the Pauli–Lubanski vector is half the four-momentum times the
chirality, at every massless four-momentum. Let `p` be a four-momentum on the positive-energy
massless shell, with `c` the speed of light, and `u` a solution of the massless Dirac equation at
`p`. Write `ρ(W^μ)` for the linear map of the component `μ` of the Pauli–Lubanski vector at `p` on
Dirac spinors, and `I` for the imaginary unit. Then `I ρ(W^μ) u = (1 / 2) p^μ γ⁵ u` for every `μ`,
with `γ⁵` the chirality `gamma5`. The proof writes `p` as `Λ • q`, with `q` the reference momentum
along the z axis and `Λ` the Lorentz transformation of an `SL(2, ℂ)` matrix `A`. The covariance of
the Pauli–Lubanski vector carries the result at `q` to `p`, and `Fermion.Dirac.rep A` commutes
with `γ⁵`. -/
lemma I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) (μ : Fin 1 ⊕ Fin 3) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 p) :
    (I • diracRepresentation (pauliLubanski p μ)) u = ((1 / 2) * p μ : ℂ) • gamma5 u := by
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨u, rfl⟩ : ∃ u', u = rep A u' :=
    ⟨rep A⁻¹ u, (Representation.self_inv_apply rep A u).symm⟩
  rw [rep_apply_mem_momentumSpaceSolutions_iff] at hu
  have key (ν : Fin 1 ⊕ Fin 3) :=
    I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem one_ne_zero ν hu
  simp only [LinearMap.smul_apply] at key
  rw [← mul_apply_eq_comp gamma5, ← rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp,
    diracRepresentation_pauliLubanski_toLorentzGroup_smul, LinearMap.smul_apply,
    LinearMap.sum_apply, Lorentz.Vector.smul_eq_sum, ofReal_sum, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply,
    smul_comm I ((Lorentz.SL2C.toLorentzGroup A).1 μ ν), ← (rep A).map_smul, key,
    (rep A).map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- At every massless four-momentum, a massless Dirac fermion has a definite helicity exactly
when it has a definite chirality. Let `p` be a four-momentum on the positive-energy massless
shell, with `c` the speed of light. Let `u` be a nonzero solution of the massless Dirac equation
at `p`, and `h` a real number. Write `ρ(W^μ)` for the linear map of the component `μ` of the
Pauli–Lubanski vector at `p` on Dirac spinors, and `I` for the imaginary unit. Then
`I ρ(W^μ) u = h p^μ u` for every `μ` exactly in two cases. Either `h = -1 / 2` and `u` is
left-handed, `γ⁵ u = -u`. Or `h = 1 / 2` and `u` is right-handed, `γ⁵ u = u`. Here `γ⁵` is the
chirality `gamma5`. -/
lemma forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_mem_massShell_zero
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c 0 p) (hu0 : u ≠ 0) (h : ℝ) :
    (∀ μ, (I • diracRepresentation (pauliLubanski p μ)) u = (h * p μ : ℂ) • u) ↔
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) :=
  forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_apply_eq
    (Lorentz.Vector.timeComponent_pos_of_mem_massShell hp).ne' hu0
    (fun μ => I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero hp μ hu) h

/-!

## D. Massless Weyl fermions

-/

/-- A massless left-handed Weyl fermion has helicity `-1 / 2` at every massless four-momentum. Let
`p` be a four-momentum on the positive-energy massless shell, with `c` the speed of light. Let `ψ`
be a left-handed spinor whose Dirac spinor `⟨ψ, 0⟩` solves the massless Dirac equation at `p`.
This is the left-handed Weyl equation. Write `ρ(W^μ)` for the matrix of the component `μ` of the
Pauli–Lubanski vector at `p` on left-handed spinors, and `I` for the imaginary unit. Then
`I ρ(W^μ) ψ = -(1 / 2) p^μ ψ` for every `μ`. -/
lemma I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_of_mem {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c 0) (μ : Fin 1 ⊕ Fin 3) {ψ : LeftHandedWeyl}
    (hψ : ⟨ψ, 0⟩ ∈ momentumSpaceSolutions c 0 p) :
    (I • leftHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ ψ.val =
      (-(1 / 2) * p μ) • ψ.val := by
  have h := congrArg (fun u : Dirac => u.left.val)
    (I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero hp μ hψ)
  simp only [LinearMap.smul_apply, diracRepresentation_apply_mk, gamma5_apply_mk, smul_mk,
    LeftHandedWeyl.val_smul, LeftHandedWeyl.val_neg] at h
  rw [smul_mulVec, h, ← Complex.coe_smul]
  match_scalars
  ring

/-- A massless dual right-handed Weyl fermion has helicity `1 / 2` at every massless
four-momentum. Let `p` be a four-momentum on the positive-energy massless shell, with `c` the
speed of light. Let `χ` be a dual right-handed spinor whose Dirac spinor `⟨0, χ⟩` solves the
massless Dirac equation at `p`. Write `ρ'(W^μ)` for the matrix of the component `μ` of the
Pauli–Lubanski vector at `p` on dual right-handed spinors, and `I` for the imaginary unit. Then
`I ρ'(W^μ) χ = (1 / 2) p^μ χ` for every `μ`. -/
lemma I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_of_mem {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c 0) (μ : Fin 1 ⊕ Fin 3) {χ : DualRightHandedWeyl}
    (hχ : ⟨0, χ⟩ ∈ momentumSpaceSolutions c 0 p) :
    (I • dualRightHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ χ.val =
      ((1 / 2) * p μ) • χ.val := by
  have h := congrArg (fun u : Dirac => u.dualRight.val)
    (I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero hp μ hχ)
  simp only [LinearMap.smul_apply, diracRepresentation_apply_mk, gamma5_apply_mk, smul_mk,
    DualRightHandedWeyl.val_smul] at h
  rw [smul_mulVec, h, ← Complex.coe_smul]
  match_scalars
  ring

/-- At every massless four-momentum, the left-handed spinors of definite helicity are exactly the
solutions of the left-handed Weyl equation, and their helicity is `-1 / 2`. Let `p` be a
four-momentum on the positive-energy massless shell, with `c` the speed of light. Let `ψ` be a
nonzero left-handed spinor and `h` a real number. Write `ρ(W^μ)` for the matrix of the component
`μ` of the Pauli–Lubanski vector at `p` on left-handed spinors, and `I` for the imaginary unit.
Then `I ρ(W^μ) ψ = h p^μ ψ` for every `μ` exactly when `h = -1 / 2` and the Dirac spinor
`⟨ψ, 0⟩` solves the massless Dirac equation at `p`. The proof writes `p` as `Λ • q`, with `q` the
reference momentum along the z axis and `Λ` the Lorentz transformation of an `SL(2, ℂ)` matrix
`A`. Helicity is Lorentz invariant, and along the z axis the result is known. -/
lemma forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_eq_iff
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) {ψ : LeftHandedWeyl}
    (hψ : ψ ≠ 0) (h : ℝ) :
    (∀ μ, (I • leftHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ ψ.val = (h * p μ) • ψ.val) ↔
      h = -(1 / 2) ∧ ⟨ψ, 0⟩ ∈ momentumSpaceSolutions c 0 p := by
  refine ⟨fun H => ?_, fun ⟨hh, hψp⟩ μ => hh ▸
    I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_of_mem hp μ hψp⟩
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨ψ, rfl⟩ : ∃ ψ', ψ = LeftHandedWeyl.rep A ψ' :=
    ⟨LeftHandedWeyl.rep A⁻¹ ψ, (Representation.self_inv_apply _ A ψ).symm⟩
  rw [forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff,
    forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff
      one_ne_zero (fun h0 => hψ (by rw [h0, map_zero]))] at H
  refine ⟨H.1, ?_⟩
  rw [← map_zero (DualRightHandedWeyl.rep A), ← rep_apply_mk,
    rep_apply_mem_momentumSpaceSolutions_iff,
    mem_momentumSpaceSolutions_masslessMomentum_iff one_ne_zero]
  exact ⟨LeftHandedWeyl.mem_span_basis_one_iff.mp H.2, congrFun DualRightHandedWeyl.val_zero 1⟩

/-- At every massless four-momentum, the dual right-handed spinors of definite helicity are
exactly the solutions of the right-handed Weyl equation, and their helicity is `1 / 2`. Let `p`
be a four-momentum on the positive-energy massless shell, with `c` the speed of light. Let `χ` be
a nonzero dual right-handed spinor and `h` a real number. Write `ρ'(W^μ)` for the matrix of the
component `μ` of the Pauli–Lubanski vector at `p` on dual right-handed spinors, and `I` for the
imaginary unit. Then `I ρ'(W^μ) χ = h p^μ χ` for every `μ` exactly when `h = 1 / 2` and the Dirac
spinor `⟨0, χ⟩` solves the massless Dirac equation at `p`. -/
lemma forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_eq_iff
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c 0) {χ : DualRightHandedWeyl}
    (hχ : χ ≠ 0) (h : ℝ) :
    (∀ μ, (I • dualRightHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ χ.val =
      (h * p μ) • χ.val) ↔
      h = 1 / 2 ∧ ⟨0, χ⟩ ∈ momentumSpaceSolutions c 0 p := by
  refine ⟨fun H => ?_, fun ⟨hh, hχp⟩ μ => hh ▸
    I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_of_mem hp μ hχp⟩
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨χ, rfl⟩ : ∃ χ', χ = DualRightHandedWeyl.rep A χ' :=
    ⟨DualRightHandedWeyl.rep A⁻¹ χ, (Representation.self_inv_apply _ A χ).symm⟩
  rw [
    forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff,
   forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff
      one_ne_zero (fun h0 => hχ (by rw [h0, map_zero]))] at H
  refine ⟨H.1, ?_⟩
  rw [← map_zero (LeftHandedWeyl.rep A), ← rep_apply_mk,
    rep_apply_mem_momentumSpaceSolutions_iff,
    mem_momentumSpaceSolutions_masslessMomentum_iff one_ne_zero]
  exact ⟨congrFun LeftHandedWeyl.val_zero 0, DualRightHandedWeyl.mem_span_basis_zero_iff.mp H.2⟩

end Dirac

end Fermion
