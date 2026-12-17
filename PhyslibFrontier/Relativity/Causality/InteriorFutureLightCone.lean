/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Causality.TimeLike
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# The chronological future

## i. Overview

The chronological future of an event `p` contains the events which an observer with mass can reach
from `p`. It is the interior of the future light cone, and Physlib calls it
`interiorFutureLightCone`. In this module we describe it in two ways: by the Minkowski product, and
by distance and elapsed time. An event is in the chronological future of `p` when its distance from
`p` is less than the elapsed time, in units where the speed of light is `1`.

## ii. Key results

- `Lorentz.Vector.mem_interiorFutureLightCone_iff` : the chronological future in terms of the
  Minkowski product.
- `Lorentz.Vector.mem_interiorFutureLightCone_iff_norm_spatialPart_lt` : the chronological future in
  terms of distance and elapsed time.
- `Lorentz.Vector.add_smul_basis_mem_interiorFutureLightCone` : an observer at rest travels into the
  chronological future.

## iii. Table of contents

- A. The Minkowski product
- B. Distance and elapsed time
- C. An observer at rest

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The Minkowski product

-/

/-- The event `q` is in the chronological future of `p` if and only if the vector from `p` to `q`
has a positive Minkowski product with itself and points to the future. -/
lemma mem_interiorFutureLightCone_iff {p q : Vector d} :
    q ∈ interiorFutureLightCone p ↔ 0 < ⟪q - p, q - p⟫ₘ ∧ 0 < (q - p).timeComponent := by
  rw [interiorFutureLightCone, Set.mem_ofPred_eq, timeLike_iff_norm_sq_pos]

/-!

## B. Distance and elapsed time

-/

/-- The event `q` is in the chronological future of `p` if and only if their distance is less than
the elapsed time, in units where the speed of light is `1`. -/
lemma mem_interiorFutureLightCone_iff_norm_spatialPart_lt {p q : Vector d} :
    q ∈ interiorFutureLightCone p ↔
      ‖q.spatialPart - p.spatialPart‖ < q.timeComponent - p.timeComponent := by
  rw [mem_interiorFutureLightCone_iff, minkowskiProduct_self_eq_sq_sub, sub_pos,
    ← spatialPart_sub, ← timeComponent_sub]
  refine ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) h.2.le).mp h.1, fun h => ?_⟩
  have h0 := (norm_nonneg _).trans_lt h
  exact ⟨(sq_lt_sq₀ (norm_nonneg _) h0.le).mpr h, h0⟩

/-!

## C. An observer at rest

-/

/-- An observer at rest at the event `p` later reaches events in the chronological future of
`p`. -/
lemma add_smul_basis_mem_interiorFutureLightCone (p : Vector d) {t : ℝ} (ht : 0 < t) :
    p + t • basis (Sum.inl 0) ∈ interiorFutureLightCone p := by
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, spatialPart_add, spatialPart_smul,
    spatialPart_basis_inl, timeComponent_add, timeComponent_smul, timeComponent_basis_sum_inl]
  simpa using ht

end Vector

end Lorentz
