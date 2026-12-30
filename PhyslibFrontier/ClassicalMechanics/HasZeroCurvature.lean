/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.IsLaxPairOn
/-!

# Zero curvature for matrix Lax pairs

## i. Overview

For a field theory in one spatial dimension, the spatial and temporal matrices generate
translations of an auxiliary vector in space and time. The compatibility condition is
zero curvature. We take time before position in both matrix fields.

## ii. Key results

- `ClassicalMechanics.hasZeroCurvature_const_space_iff` recovers ordinary Lax evolution
  for spatially uniform matrices.

## iii. Table of contents

- A. Compatibility of spatial and temporal evolution

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 3.2](https://arxiv.org/pdf/1606.02946#page=13).
  [ref: torrielli2016integrability]

-/

@[expose] public section

namespace ClassicalMechanics

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-!

## A. Compatibility of spatial and temporal evolution

-/

/-- The spatial matrix `L` and temporal matrix `M` satisfy the zero curvature equation
on the whole space-time plane. The auxiliary equations use positive generators. -/
structure HasZeroCurvature (L M : ℝ → ℝ → Matrix ι ι 𝕜) : Prop where
  /-- The spatial matrix has a time derivative. -/
  time : ∀ x i j, Differentiable ℝ (fun t => L t x i j)
  /-- The temporal matrix has a spatial derivative. -/
  space : ∀ t i j, Differentiable ℝ (fun x => M t x i j)
  /-- The time derivative of the spatial Lax matrix minus the spatial derivative of the
  temporal Lax matrix equals the commutator of the temporal matrix with the spatial matrix. -/
  equation : ∀ t x i j, deriv (fun s => L s x i j) t - deriv (fun y => M t y i j) x =
    (M t x * L t x - L t x * M t x) i j

/-- For spatially uniform matrices zero curvature is precisely the ordinary Lax equation. -/
lemma hasZeroCurvature_const_space_iff (L M : ℝ → Matrix ι ι 𝕜) :
    HasZeroCurvature (fun t _ => L t) (fun t _ => M t) ↔ IsLaxPairOn L M Set.univ := by
  constructor
  · intro h t _ i j
    have he := h.equation t 0 i j
    simp only [deriv_const, sub_zero] at he
    rw [← he]
    exact (h.time 0 i j t).hasDerivAt
  · intro h
    refine ⟨fun _ i j t => (h t trivial i j).differentiableAt,
      fun t i j => differentiable_const _, ?_⟩
    intro t x i j
    simpa using (h t trivial i j).deriv

end ClassicalMechanics
