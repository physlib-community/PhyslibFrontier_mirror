/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.Minkowski
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedTimelikeCurve.Minkowski
/-!

# The chronological future in flat spacetime

## i. Overview

In flat spacetime the events which an observer with mass can reach from an event `p` are those
strictly inside the future light cone of `p`. Physlib calls this set `interiorFutureLightCone`. So
the chronological future defined by chains of future-directed timelike curves agrees with the one
of special relativity.

## ii. Key results

- `LorentzianMetric.TimeOrientation.minkowski_chronologicalFuture` : the chronological future in
  flat spacetime is the interior of the future light cone.
- `LorentzianMetric.TimeOrientation.minkowski_chronologicalPast` : the chronological past in flat
  spacetime is the interior of the past light cone.

## iii. Table of contents

- A. The chronological future and past

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (the chronological relation),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS2>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 14, the section on
  causality relations. [ref: oneill1983semi]

-/

@[expose] public section

open Set Manifold Lorentz Lorentz.Vector

open scoped Manifold ContDiff

namespace GeneralRelativity

namespace LorentzianMetric

namespace TimeOrientation

variable {d : ℕ} {n : WithTop ℕ∞}

/-!

## A. The chronological future and past

-/

/-- In flat spacetime an observer can reach exactly the events strictly inside the future light
cone of the start. -/
lemma minkowski_chronologicalFuture (p : SpaceTime d) :
    (minkowski d n).chronologicalFuture p = interiorFutureLightCone p := by
  ext q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hstep =>
      obtain ⟨γ, a, b, hab, hγ, rfl, rfl⟩ := hstep
      exact hγ.minkowski_mem_interiorFutureLightCone hab
    | tail _ hstep ih =>
      obtain ⟨γ, a, b, hab, hγ, rfl, rfl⟩ := hstep
      exact mem_interiorFutureLightCone_of_mem_of_causallyFollows ih
        (causallyFollows_iff.mpr (Or.inl (hγ.minkowski_mem_interiorFutureLightCone hab)))
  · have hv : q - p ∈ interiorFutureLightCone 0 := by
      rw [mem_interiorFutureLightCone_zero_iff, spatialPart_sub, timeComponent_sub]
      exact mem_interiorFutureLightCone_iff_norm_spatialPart_lt.mp h
    have hγ := minkowski_isFutureDirectedTimelikeCurveOn_add_smul (n := n) p hv
      (uniqueDiffOn_Icc zero_lt_one)
    simpa using hγ.apply_mem_chronologicalFuture ordConnected_Icc (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- In flat spacetime an observer can reach an event exactly from the events strictly inside its
past light cone. -/
lemma minkowski_chronologicalPast (p : SpaceTime d) :
    (minkowski d n).chronologicalPast p = interiorPastLightCone p := by
  ext q
  rw [mem_chronologicalPast_iff, minkowski_chronologicalFuture,
    mem_interiorPastLightCone_iff_mem_interiorFutureLightCone]

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
