/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Trace
/-!

# Matrix Lax pairs

## i. Overview

A Lax representation encodes the dynamics along a trajectory in two matrices. The generator
`M` evolves the Lax matrix `L` by the commutator `M t * L t - L t * M t`.
We impose this equation
entry by entry in a real time coordinate, allowing real or complex matrices.

Products of matrices evolving under a common generator obey the same equation. This gives
conserved traces of powers and also of mixed products. Conservation alone does not imply
functional independence or involution of these quantities.

## ii. Key results

- `ClassicalMechanics.IsLaxPairOn.mul` gives the product rule for Lax matrices.
- `ClassicalMechanics.IsLaxPairOn.trace_pow_eq` gives the conserved charges.

## iii. Table of contents

- A. Lax evolution
- B. Conserved traces

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 3.1, equations (3.1)–(3.2)](https://arxiv.org/pdf/1606.02946#page=10).
  [ref: torrielli2016integrability]

-/

@[expose] public section

namespace ClassicalMechanics

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-!

## A. Lax evolution

-/

/-- The Lax matrix `L` evolves under the generator `M` at every time in the set `s`. -/
def IsLaxPairOn (L M : ℝ → Matrix ι ι 𝕜) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i j, HasDerivAt (fun u => L u i j) ((M t * L t - L t * M t) i j) t

namespace IsLaxPairOn

variable {L K M : ℝ → Matrix ι ι 𝕜} {s : Set ℝ}

/-- The sum of two Lax matrices with a common generator evolves under that generator. -/
lemma add (hL : IsLaxPairOn L M s) (hK : IsLaxPairOn K M s) :
    IsLaxPairOn (fun t => L t + K t) M s := by
  intro t ht i j
  simpa only [mul_add, add_mul, Matrix.add_apply, Matrix.sub_apply, add_sub_add_comm]
    using (hL t ht i j).fun_add (hK t ht i j)

/-- The product of two Lax matrices with a common generator evolves under that generator. -/
lemma mul (hL : IsLaxPairOn L M s) (hK : IsLaxPairOn K M s) :
    IsLaxPairOn (fun t => L t * K t) M s := by
  intro t ht i j
  rw [show M t * (L t * K t) - L t * K t * M t =
      (M t * L t - L t * M t) * K t + L t * (M t * K t - K t * M t) by
    simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]]
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hL t ht i k).mul (hK t ht k j)

/-- Every nonnegative integer power of a Lax matrix evolves under the original generator. -/
lemma pow [DecidableEq ι] (hL : IsLaxPairOn L M s) (n : ℕ) :
    IsLaxPairOn (fun t => L t ^ n) M s := by
  induction n with
  | zero =>
    intro t _ i j
    simpa using hasDerivAt_const t ((1 : Matrix ι ι 𝕜) i j)
  | succ n ih => simpa only [pow_succ] using ih.mul hL

/-!

## B. Conserved traces

-/

/-- The trace of a Lax matrix has zero time derivative. -/
lemma hasDerivAt_trace (hL : IsLaxPairOn L M s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u => (L u).trace) 0 t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hL t ht i i
  have hz : (M t * L t - L t * M t).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [← hz]
  exact h

/-- The trace of a Lax matrix is constant on a time interval. -/
lemma trace_eq (hL : IsLaxPairOn L M s) (hs : Convex ℝ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : (L a).trace = (L b).trace := by
  have h := hs.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t ht => (hL.hasDerivAt_trace ht).differentiableAt)
    (fun t ht => by rw [(hL.hasDerivAt_trace ht).deriv, norm_zero]) hb ha
  simpa [sub_eq_zero] using h

/-- The traces of all nonnegative integer powers of the Lax matrix are conserved. -/
lemma trace_pow_eq [DecidableEq ι] (hL : IsLaxPairOn L M s) (n : ℕ)
    (hs : Convex ℝ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    (L a ^ n).trace = (L b ^ n).trace :=
  (hL.pow n).trace_eq hs ha hb

end IsLaxPairOn

end ClassicalMechanics
