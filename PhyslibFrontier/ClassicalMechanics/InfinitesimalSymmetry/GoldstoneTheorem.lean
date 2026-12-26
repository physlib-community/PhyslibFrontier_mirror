/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PhyslibFrontier.ClassicalMechanics.InfinitesimalSymmetry.Basic
public import PhyslibFrontier.ClassicalMechanics.MassMatrix.Basic
/-!

# Goldstone's theorem

## i. Overview

Let `T` be an infinitesimal symmetry of a potential `V` on a real vector space `E`, and let `φ₀` be
an equilibrium, `∂V(φ₀) = 0`. At such an equilibrium, moving `φ₀` along the symmetry to
`φ₀ + ε T φ₀` costs no energy to second order in `ε`. Goldstone's theorem makes this precise.
If `V` is twice continuously differentiable at `φ₀`, then `T φ₀` lies in the kernel of the Hessian
of `V`, `∂²V(φ₀)(T φ₀, χ) = 0` for every `χ`.

The mass matrix `M` of `V` at `φ₀` needs an inner product on `E`, which comes from the kinetic
energy. In terms of `M`, the theorem says that `T φ₀` is a massless mode, `M (T φ₀) = 0`.

The theorem is named after Goldstone, who found massless bosons in field theories with a broken
symmetry in 1961. Goldstone, Salam and Weinberg proved it in quantum field theory in 1962. This file
proves the version for a classical potential.

When `T φ₀ ≠ 0`, the symmetry is spontaneously broken by `φ₀`, and `T φ₀` is a Goldstone mode.
The case of interest is a minimum of the potential, the classical vacuum.

## ii. Key results

- `ClassicalMechanics.IsInfinitesimalSymmetry.fderiv_fderiv_apply_eq_zero` : `T φ₀` lies in the
  kernel of the Hessian of the potential at an equilibrium `φ₀`.
- `ClassicalMechanics.IsInfinitesimalSymmetry.goldstone_theorem` : Goldstone's theorem,
  `M (T φ₀) = 0` at an equilibrium `φ₀`.
- `ClassicalMechanics.IsInfinitesimalSymmetry.goldstone_theorem_of_isLocalMin` : the same at a
  minimum of the potential.

## iii. Table of contents

- A. The kernel of the Hessian
- B. Goldstone's theorem

## iv. References

* J. Goldstone, Field Theories with Superconductor Solutions, Nuovo Cimento 19 (1961), 154–164,
  abstract (solutions with less symmetry than the Lagrangian, which contain massless bosons).
  <https://doi.org/10.1007/BF02812722>. [ref: goldstone_1961]
* J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127 (1962), 965–970,
  abstract (proofs of Goldstone's conjecture in quantum field theory).
  <https://doi.org/10.1103/PhysRev.127.965>. [ref: goldstone_salam_weinberg_1962]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (Goldstone's theorem for a classical potential, where every generator that does not leave the
  minimum unchanged gives a zero eigenvalue of the mass matrix). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace ClassicalMechanics

namespace IsInfinitesimalSymmetry

/-!

## A. The kernel of the Hessian

-/

/-- At an equilibrium `φ₀` of a potential `V` that is twice continuously differentiable there, the
direction `T φ₀` of an infinitesimal symmetry `T` lies in the kernel of the Hessian of `V`. -/
lemma fderiv_fderiv_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {T : E →L[ℝ] E} {φ₀ : E} (hT : IsInfinitesimalSymmetry V T)
    (hV : ContDiffAt ℝ 2 V φ₀) (hφ₀ : fderiv ℝ V φ₀ = 0) :
    fderiv ℝ (fderiv ℝ V) φ₀ (T φ₀) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ V) φ₀ :=
    (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext χ
  rw [hV.isSymmSndFDerivAt (by simp)]
  simpa [hφ₀] using hT.fderiv_fderiv_apply_add_fderiv_apply_eq_zero hd χ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : E → ℝ} {T : E →L[ℝ] E} {φ₀ : E}

/-!

## B. Goldstone's theorem

-/

/-- Goldstone's theorem. At an equilibrium `φ₀` of a potential `V` that is twice continuously
differentiable there, the direction `T φ₀` of an infinitesimal symmetry `T` is a massless mode. -/
lemma goldstone_theorem (hT : IsInfinitesimalSymmetry V T) (hV : ContDiffAt ℝ 2 V φ₀)
    (hφ₀ : fderiv ℝ V φ₀ = 0) : massMatrix V φ₀ (T φ₀) = 0 :=
  (massMatrix_apply_eq_zero_iff hV _).mpr fun χ => by
    simp [hT.fderiv_fderiv_apply_eq_zero hV hφ₀]

/-- Goldstone's theorem at a minimum. At a minimum `φ₀` of a potential `V` that is twice
continuously differentiable there, the direction `T φ₀` of an infinitesimal symmetry `T` is a
massless mode. -/
lemma goldstone_theorem_of_isLocalMin (hT : IsInfinitesimalSymmetry V T)
    (hV : ContDiffAt ℝ 2 V φ₀) (hφ₀ : IsLocalMin V φ₀) : massMatrix V φ₀ (T φ₀) = 0 :=
  hT.goldstone_theorem hV hφ₀.fderiv_eq_zero

end IsInfinitesimalSymmetry

end ClassicalMechanics
