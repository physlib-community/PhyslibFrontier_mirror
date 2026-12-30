/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.IsMomentumPermutation
public import PhyslibFrontier.QFT.TwoToTwoKinematics.RespectsCharge
/-!

# Allowed charges of a two-particle amplitude

## i. Overview

We collect the additive charges compatible with a family of complex amplitudes.
For continuous charges the selection rule can constrain even a zero of the amplitude.

## ii. Key results

- `TwoToTwoKinematics.chargeDefect_eq_zero_of_dense` : conservation extends across amplitude zeros.

## iii. Table of contents

- A. Charges allowed by a family of amplitudes

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

namespace TwoToTwoKinematics

/-!

## A. Charges allowed by a family of amplitudes

-/

variable {V : Type*} [AddCommGroup V]
variable {X : Type*} (k : X → TwoToTwoKinematics V) (A : X → ℂ)

/-- The real vector space of diagonal one-particle charges allowed by an amplitude `A`
on a family of scattering configurations `k`. -/
def allowedCharges : Submodule ℝ (V → ℝ) where
  carrier := {q | ∀ x, (k x).RespectsCharge (A x) q}
  zero_mem' x := by simp [RespectsCharge, chargeDefect]
  add_mem' {q r} hq hr x := by
    rw [RespectsCharge, chargeDefect_add, Complex.ofReal_add, add_mul, hq x, hr x, add_zero]
  smul_mem' a q hq x := by
    rw [RespectsCharge, chargeDefect_smul, Complex.ofReal_mul, mul_assoc, hq x, mul_zero]

lemma mem_allowedCharges_iff (q : V → ℝ) :
    q ∈ allowedCharges k A ↔ ∀ x, (k x).RespectsCharge (A x) q := Iff.rfl

/-- A linear combination of momentum components plus a constant is always allowed. -/
lemma affine_mem_allowedCharges [Module ℝ V] (f : V →ₗ[ℝ] ℝ) (a : ℝ) :
    (fun p => f p + a) ∈ allowedCharges k A := by
  rw [mem_allowedCharges_iff]
  intro x
  have h := (k x).chargeDefect_add f.toAddMonoidHom (fun _ => a)
  rw [chargeDefect_addMonoidHom, chargeDefect_const, add_zero] at h
  exact mul_eq_zero_of_left (Complex.ofReal_eq_zero.mpr h) _

section

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [TopologicalSpace X]

/-- A continuous allowed charge is conserved everywhere on a continuous family with
nonzero amplitude on a dense set. -/
lemma chargeDefect_eq_zero_of_dense (hk : Continuous k) (hA : Dense {x | A x ≠ 0})
    {q : V → ℝ} (hq : Continuous q) (h : q ∈ allowedCharges k A) (x : X) :
    (k x).chargeDefect q = 0 := by
  have hc : IsClosed {y | (k y).chargeDefect q = 0} :=
    isClosed_eq ((continuous_chargeDefect hq).comp hk) continuous_const
  exact closure_minimal (s := {y | A y ≠ 0})
    (fun y hy => ((k y).respectsCharge_iff_of_ne_zero hy q).mp (h y)) hc (hA x)

end

variable [Module ℝ V]

/-- All squared projections of one-particle momentum are allowed exactly when every
transition with nonzero amplitude preserves the unordered momentum pair. -/
lemma forall_squared_mem_allowedCharges_iff :
    (∀ f : V →ₗ[ℝ] ℝ, (fun p => f p ^ 2) ∈ allowedCharges k A) ↔
      ∀ x, A x ≠ 0 → (k x).IsMomentumPermutation := by
  constructor
  · intro h x hx
    exact (k x).forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation.mp fun f =>
      ((k x).respectsCharge_iff_of_ne_zero hx _).mp (h f x)
  · intro h f x
    by_cases hx : A x = 0
    · simp [RespectsCharge, hx]
    exact ((k x).respectsCharge_iff_of_ne_zero hx _).mpr ((h x hx).chargeDefect_eq_zero _)

/-- Allowing the additive tensor formed from the tensor square of each particle's momentum
restricts scattering as much as allowing every diagonal charge. -/
lemma forall_squared_mem_allowedCharges_iff_eq_top :
    (∀ f : V →ₗ[ℝ] ℝ, (fun p => f p ^ 2) ∈ allowedCharges k A) ↔
      allowedCharges k A = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro q _ x
    by_cases hx : A x = 0
    · simp [RespectsCharge, hx]
    have hp := (forall_squared_mem_allowedCharges_iff k A).mp h x hx
    exact ((k x).respectsCharge_iff_of_ne_zero hx _).mpr (hp.chargeDefect_eq_zero q)
  · intro h f
    rw [h]
    exact Submodule.mem_top

/-- In a continuous family of configurations with nonzero amplitude on a dense set,
any momentum redistribution excludes at least one quadratic charge. -/
lemma exists_squared_notMem_allowedCharges_of_dense [TopologicalSpace X] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (hk : Continuous k) (hA : Dense {x | A x ≠ 0})
    (hc : ∀ f : V →ₗ[ℝ] ℝ, Continuous f) {x : X} (hx : ¬ (k x).IsMomentumPermutation) :
    ∃ f : V →ₗ[ℝ] ℝ, (fun p => f p ^ 2) ∉ allowedCharges k A := by
  by_contra! h
  apply hx
  exact (k x).forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation.mp fun f =>
    chargeDefect_eq_zero_of_dense k A hk hA ((hc f).pow 2) (h f) x

end TwoToTwoKinematics
