/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.DeriveFintype -- shake: keep (deriving handlers not tracked yet)
/-!

# Ising spins

## i. Overview

An Ising spin is a classical magnetic moment that points either up or down. Its value is `1` for
spin up and `-1` for spin down. The spin flip exchanges the two directions and reverses the sign
of the value.

The interaction of two Ising spins depends only on the product of their values. This product is
`1` when the spins are aligned and `-1` when they are opposite.

Spins are ordered by their value, with spin down below spin up. Two configurations can then be
compared site by site.

In statistical mechanics a spin is a random variable. Every set of spin values is an event, so
it can be given a probability.

## ii. Key results

- `IsingSpin` : a spin pointing up or down.
- `IsingSpin.toReal` : the value of a spin, `1` or `-1`.
- `IsingSpin.toReal_neg` : the spin flip reverses the sign of the value.
- `IsingSpin.toReal_mul_toReal_eq_one_iff` : the product of the values of two spins is `1` exactly
  when the spins are aligned.
- `IsingSpin.toReal_monotone` : a larger spin has a larger value.

## iii. Table of contents

- A. The value of a spin
- B. The spin flip
- C. Pairs of spins
- D. The order of spins
- E. Events

## iv. References

* E. Ising, Beitrag zur Theorie des Ferromagnetismus, Z. Phys. 31 (1925), pp. 253–258, second
  section (the linear chain, whose elements take only two orientations).
  <https://doi.org/10.1007/BF02980577>. [ref: ising_1925]
* H. Duminil-Copin, Lectures on the Ising and Potts models on the hypercubic lattice,
  Section 1.1.1 (the spin space of the Ising model), <https://arxiv.org/pdf/1707.00520#page=3>.
  [ref: duminil_copin_ising_potts_2017]

-/

@[expose] public section

namespace Physlib.CondensedMatter

/-- An Ising spin, a classical magnetic moment that points either up or down. It is named after
Ernst Ising, who used such spins in a model of a magnet (Ising 1925). -/
inductive IsingSpin
  /-- The spin pointing up. -/
  | up
  /-- The spin pointing down. -/
  | down
  deriving DecidableEq, Fintype

namespace IsingSpin

/-- There is at least one spin direction, so every region of a lattice has at least one spin
configuration. -/
instance : Nonempty IsingSpin := ⟨up⟩

/-- A sum over the two spin directions has one term for spin up and one for spin down. -/
lemma sum_univ {M : Type*} [AddCommMonoid M] (f : IsingSpin → M) : ∑ s, f s = f up + f down :=
  Finset.sum_pair (by decide : up ≠ down)

/-! ## A. The value of a spin -/

/-- The value of a spin, `1` for spin up and `-1` for spin down. -/
noncomputable def toReal : IsingSpin → ℝ
  | up => 1
  | down => -1

/-- Spin up has the value `1`. -/
@[simp] lemma toReal_up : up.toReal = 1 := rfl

/-- Spin down has the value `-1`. -/
@[simp] lemma toReal_down : down.toReal = -1 := rfl

/-- The two spins have different values. -/
lemma toReal_injective : Function.Injective toReal := by
  intro s t h
  cases s <;> cases t <;> first | rfl | norm_num at h

/-- The value of a spin has magnitude one. -/
@[simp] lemma abs_toReal (s : IsingSpin) : |s.toReal| = 1 := by
  cases s <;> simp

/-- The value of a spin squares to one. -/
@[simp] lemma toReal_mul_self (s : IsingSpin) : s.toReal * s.toReal = 1 := by
  cases s <;> simp

/-! ## B. The spin flip -/

/-- The spin flip, which exchanges spin up and spin down. -/
instance : InvolutiveNeg IsingSpin where
  neg
    | up => down
    | down => up
  neg_neg s := by cases s <;> rfl

/-- Flipping spin up gives spin down. -/
@[simp] lemma neg_up : -up = down := rfl

/-- Flipping spin down gives spin up. -/
@[simp] lemma neg_down : -down = up := rfl

/-- Flipping a spin reverses the sign of its value. -/
@[simp] lemma toReal_neg (s : IsingSpin) : (-s).toReal = -s.toReal := by
  cases s <;> simp

/-- A flipped spin points in the other direction. -/
lemma neg_ne_self (s : IsingSpin) : -s ≠ s := by
  cases s <;> simp

/-! ## C. Pairs of spins -/

/-- The product of the values of two spins is `1` exactly when the spins are aligned. -/
lemma toReal_mul_toReal_eq_one_iff (s t : IsingSpin) : s.toReal * t.toReal = 1 ↔ s = t := by
  cases s <;> cases t <;> norm_num

/-- The product of the values of two spins is `-1` exactly when the spins are opposite. -/
lemma toReal_mul_toReal_eq_neg_one_iff (s t : IsingSpin) :
    s.toReal * t.toReal = -1 ↔ s = -t := by
  cases s <;> cases t <;> norm_num

/-- The product of the values of two spins has magnitude one. -/
lemma abs_toReal_mul_toReal (s t : IsingSpin) : |s.toReal * t.toReal| = 1 := by
  simp [abs_mul]

/-- The product of the values of two spins is at most one. -/
lemma toReal_mul_toReal_le_one (s t : IsingSpin) : s.toReal * t.toReal ≤ 1 :=
  (le_abs_self _).trans (abs_toReal_mul_toReal s t).le

/-! ## D. The order of spins -/

/-- Spins are ordered by their value, with spin down below spin up. -/
instance : LinearOrder IsingSpin where
  le s t := s = down ∨ t = up
  le_refl s := by cases s <;> simp
  le_trans s t u := by cases s <;> cases t <;> cases u <;> simp
  le_antisymm s t := by cases s <;> cases t <;> simp
  le_total s t := by cases s <;> cases t <;> simp
  toDecidableLE s t := inferInstanceAs (Decidable (s = down ∨ t = up))
  toDecidableEq := inferInstance

/-- Every spin is at most spin up. -/
@[simp] lemma le_up (s : IsingSpin) : s ≤ up := Or.inr rfl

/-- Every spin is at least spin down. -/
@[simp] lemma down_le (s : IsingSpin) : down ≤ s := Or.inl rfl

/-- A larger spin has a larger value. -/
lemma toReal_monotone : Monotone toReal := by
  intro s t h
  cases s <;> cases t <;> first | exact absurd h (by decide) | norm_num

/-- When one spin lies below another, their values differ by two. -/
lemma toReal_sub_toReal_of_lt {s t : IsingSpin} (h : s < t) : t.toReal - s.toReal = 2 := by
  cases s <;> cases t <;> first | exact absurd h (by decide) | norm_num

/-! ## E. Events -/

/-- A spin takes only two values. Every set of spin values is an event, so it can be given a
probability. -/
instance : MeasurableSpace IsingSpin := ⊤

instance : DiscreteMeasurableSpace IsingSpin := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end IsingSpin

end Physlib.CondensedMatter
