/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedCurve.Minkowski
/-!

# The causal future in flat spacetime

## i. Overview

In flat spacetime the events which a signal can reach from an event `p` are those inside or on the
future light cone of `p`. This is the relation which Physlib calls `causallyFollows`. So the causal
future defined by chains of future-directed curves agrees with the one of special relativity.

A signal can go straight from `p` to every such event. Conversely, along a future-directed curve
the time which has passed is at least the distance covered, so no chain of such curves leaves the
light cone.

## ii. Key results

- `LorentzianMetric.TimeOrientation.minkowski_causalFuture` : the causal future in flat spacetime
  is the set of events which causally follow the event.
- `LorentzianMetric.TimeOrientation.minkowski_causalPast` : the causal past in flat spacetime is
  the set of events which causally precede the event.

## iii. Table of contents

- A. The causal future and past

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (the causal relation and the causal future),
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

## A. The causal future and past

-/

/-- In flat spacetime a signal can reach exactly the events which causally follow its source. -/
lemma minkowski_causalFuture (p : SpaceTime d) :
    (minkowski d n).causalFuture p = {q | causallyFollows p q} := by
  ext q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact causallyFollows_refl p
    | tail _ hstep ih =>
      obtain ⟨γ, a, b, hab, hγ, rfl, rfl⟩ := hstep
      exact causallyFollows_trans ih (hγ.minkowski_causallyFollows hab.le)
  · rcases eq_or_ne (q - p) 0 with h0 | h0
    · rw [sub_eq_zero.mp h0]
      exact (minkowski d n).self_mem_causalFuture p
    · have hγ := minkowski_isFutureDirectedCurveOn_add_smul (n := n) p h0
        (causallyFollows_zero_sub h) (uniqueDiffOn_Icc zero_lt_one)
      simpa using hγ.apply_mem_causalFuture ordConnected_Icc (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- In flat spacetime the events which can send a signal to an event are exactly those which
causally precede it. -/
lemma minkowski_causalPast (p : SpaceTime d) :
    (minkowski d n).causalPast p = {q | causallyPrecedes p q} := by
  ext q
  rw [mem_causalPast_iff, minkowski_causalFuture]
  exact causallyPrecedes_iff_causallyFollows.symm

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
