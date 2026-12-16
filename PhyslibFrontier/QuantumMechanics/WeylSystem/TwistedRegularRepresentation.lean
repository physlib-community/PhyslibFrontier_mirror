/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Operators.TwistedTranslationOperator
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsRegular
/-!

# The twisted regular representation of the Weyl relations

## i. Overview

The Weyl relations have a representation for every phase space `V` with an antisymmetric form `ω`,
even for the infinite-dimensional phase space of a quantum field. A state assigns a complex
amplitude `ψ(y)` to each phase-space vector `y`, with `∑_y |ψ(y)|² < ∞`. The Weyl operator `W(x)`
translates the amplitudes by `x` and multiplies them by a phase,
`(W(x) ψ)(y) = e^{iω(x, y)/2} ψ(y + x)`. This is the operator `twistedTranslationOperator`.

This is called the twisted regular representation. The name comes from the regular representation of
a group, which acts by translating functions on the group. Here the group is `V` with addition. The
twist is the phase.

The representation shows that the Weyl relations are consistent, and it is used to construct the
Weyl algebra in `WeylAlgebra`. It does not describe a particle. The translates of a state
concentrated at one point are orthogonal to each other, however small the translation is. So
`W(t x)` is not continuous in `t`, and there are no position and momentum operators.

## ii. Key results

- `WeylSystem.twistedRegularRepresentation` : the operators `(W(x) ψ)(y) = e^{iω(x, y)/2} ψ(y + x)`
  form a Weyl system.
- `WeylSystem.not_isRegular_twistedRegularRepresentation` : on a nonzero phase space, this Weyl
  system is not regular in the sense of `WeylSystem.IsRegular`.

## iii. Table of contents

- A. The Weyl system
- B. Failure of regularity

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3 (the Weyl relations), https://arxiv.org/pdf/math-ph/0511030#page=9.
  [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations).
  [ref: hall2013quantum]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

namespace WeylSystem

open Complex
open scoped ENNReal InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}

/-!

## A. The Weyl system

-/

/-- For an antisymmetric form `ω`, the operators `twistedTranslationOperator ω x`, one for each
phase-space vector `x`, form a Weyl system. They act on the Hilbert space of square-summable
amplitudes on phase space. The Weyl system exists for every antisymmetric form and every phase
space, including infinite-dimensional ones. `WeylAlgebra` is constructed from it.

Here "regular" refers to the regular representation of a group, which acts by translations. It does
not mean `WeylSystem.IsRegular`, i.e. that the groups `t ↦ W(t x)` are strongly continuous. This
Weyl system does not have that property unless the phase space is zero. -/
def twistedRegularRepresentation (hω : ω.IsAlt) :
    WeylSystem ω (lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) where
  toFun := twistedTranslationOperator ω
  apply_zero' := by
    ext ψ y
    simp [twistedTranslationOperator_apply]
  star_apply' x := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ => ?_).symm
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.addRight x).tsum_eq]
    refine tsum_congr fun y => ?_
    simp only [twistedTranslationOperator_apply, RCLike.inner_apply, map_mul, Equiv.coe_addRight,
      ← exp_conj]
    simp [hω x, conj_ofNat]
    ring_nf
  apply_mul_apply' x y := by
    ext ψ z
    simp only [mul_apply_eq_comp, twistedTranslationOperator_apply, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add, add_assoc]
    congr 2
    simp only [map_add, LinearMap.add_apply, ← LinearMap.IsAlt.neg hω x y]
    push_cast
    ring

lemma twistedRegularRepresentation_apply (hω : ω.IsAlt) (x : V) :
    twistedRegularRepresentation hω x = twistedTranslationOperator ω x := rfl

/-!

## B. Failure of regularity

-/

/-- The twisted regular representation of a nonzero phase space is not regular in the sense of
`WeylSystem.IsRegular`: the Weyl operators `W(t x)` are not strongly continuous in the real
parameter `t`. Let `ψ` be the state concentrated at the origin and `x ≠ 0` a phase-space vector. The
amplitude of `W(t x) ψ` at the origin is `1` for `t = 0` and `0` for every other `t`. So `W(t x)` is
not `e^{itΦ(x)}` for any self-adjoint field operator `Φ(x)`. -/
lemma not_isRegular_twistedRegularRepresentation [Nontrivial V] (hω : ω.IsAlt) :
    ¬ (twistedRegularRepresentation hω).IsRegular := by
  classical
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let ψ : lp (fun _ : V => ℂ) 2 := lp.single 2 0 1
  have hψ (t : ℝ) : ⟪ψ, twistedRegularRepresentation hω (t • x) ψ⟫_ℂ = if t = 0 then 1 else 0 := by
    rw [lp.inner_single_left]
    simp [twistedRegularRepresentation_apply, twistedTranslationOperator_apply, ψ,
      Pi.single_apply, hx]
  have hcont : Continuous fun t : ℝ => (if t = 0 then 1 else 0 : ℂ) :=
    (continuous_const.inner (h x ψ)).congr hψ
  have hclosed : IsOpen ({0} : Set ℝ) := by
    convert (isOpen_ne (x := (0 : ℂ))).preimage hcont
    ext t
    simp
  exact not_isOpen_singleton 0 hclosed

end WeylSystem

end QuantumMechanics
