/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Causality.LightLike
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# The future light cone

## i. Overview

The future light cone of an event `p` contains the events which a light signal from `p` can reach.
Physlib calls it `futureLightConeBoundary`. In this module we describe it in two ways: by the
Minkowski product, and by distance and elapsed time. Light travels at speed `1` in our units, so an
event is on the light cone of `p` when its distance from `p` equals the elapsed time.

## ii. Key results

- `Lorentz.Vector.mem_futureLightConeBoundary_iff` : the light cone in terms of the Minkowski
  product.
- `Lorentz.Vector.mem_futureLightConeBoundary_iff_norm_spatialPart_eq` : the light cone in terms of
  distance and elapsed time.

## iii. Table of contents

- A. The Minkowski product
- B. Distance and elapsed time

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

/-- The event `q` is on the future light cone of `p` if and only if the vector from `p` to `q` has
zero Minkowski product with itself and does not point to the past. -/
lemma mem_futureLightConeBoundary_iff {p q : Vector d} :
    q ∈ futureLightConeBoundary p ↔ ⟪q - p, q - p⟫ₘ = 0 ∧ 0 ≤ (q - p).timeComponent := by
  rw [futureLightConeBoundary, Set.mem_ofPred_eq, lightLike_iff_norm_sq_zero]

/-!

## B. Distance and elapsed time

-/

/-- The event `q` is on the future light cone of `p` if and only if their distance equals the
elapsed time, in units where the speed of light is `1`. -/
lemma mem_futureLightConeBoundary_iff_norm_spatialPart_eq {p q : Vector d} :
    q ∈ futureLightConeBoundary p ↔
      ‖q.spatialPart - p.spatialPart‖ = q.timeComponent - p.timeComponent := by
  rw [mem_futureLightConeBoundary_iff, minkowskiProduct_self_eq_sq_sub, sub_eq_zero,
    ← spatialPart_sub, ← timeComponent_sub]
  exact ⟨fun h => ((sq_eq_sq₀ h.2 (norm_nonneg _)).mp h.1).symm,
    fun h => ⟨congrArg (· ^ 2) h.symm, (norm_nonneg _).trans h.le⟩⟩

end Vector

end Lorentz
