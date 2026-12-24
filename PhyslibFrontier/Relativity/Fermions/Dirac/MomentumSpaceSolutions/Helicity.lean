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

## ii. Key results

- `Fermion.Dirac.I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem` : on the
  massless solutions along the z axis, `I ρ(W^μ)` is `1 / 2` times the four-momentum times `γ⁵`.
- `Fermion.Dirac.forall_I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_eq_iff` :
  a nonzero massless solution has a definite helicity exactly when it has a definite chirality,
  and its helicity is then half its chirality.

## iii. Table of contents

- A. The Pauli–Lubanski vector on massless solutions
- B. Helicity and chirality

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
      (h = -(1 / 2) ∧ gamma5 u = -u) ∨ (h = 1 / 2 ∧ gamma5 u = u) := by
  simp only [I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem hE _ hu]
  constructor
  · intro H
    have hEc : (E / c.val : ℂ) ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr hE) (ofReal_ne_zero.mpr c.val_pos.ne')
    have h5 : gamma5 u = ((2 * h : ℝ) : ℂ) • u := by
      have h' := congrArg ((2 / (E / c.val : ℂ)) • ·) (H (Sum.inl 0))
      simp only [Lorentz.Vector.masslessMomentum_apply_inl, smul_smul, ofReal_div] at h'
      rwa [show 2 / (E / c.val : ℂ) * (1 / 2 * (E / c.val)) = 1 by field_simp, one_smul,
        show 2 / (E / c.val : ℂ) * (h * (E / c.val)) = ((2 * h : ℝ) : ℂ) by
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

end Dirac

end Fermion
