/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.Minkowski
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.Basic
/-!

# The time orientation of flat spacetime

## i. Overview

In flat spacetime `SpaceTime d` the future is chosen by the observers at rest. Their velocity
`basis (Sum.inl 0)` is the same at every event, so it is a continuous timelike vector field of the
Minkowski metric, and a time orientation.

For this time orientation a causal vector is future-directed exactly when its time component is
positive, which is Physlib's `Lorentz.Vector.isFutureDirected`. So the future-directed vectors are
the nonzero vectors of Physlib's causal future of the origin, and the future-directed timelike
vectors are Physlib's interior of the future light cone. A causal vector is past-directed exactly
when its time component is negative, which is Physlib's `Lorentz.Vector.isPastDirected`.

## ii. Key results

- `LorentzianMetric.TimeOrientation.minkowski` : the time orientation of flat spacetime given by
  the observers at rest.
- `LorentzianMetric.TimeOrientation.minkowski_isFutureDirected_iff` : the future-directed vectors
  are the causal vectors with positive time component.
- `LorentzianMetric.TimeOrientation.minkowski_isFutureDirected_iff_ne_zero_and_causallyFollows` :
  the future-directed vectors are the nonzero vectors of the causal future of the origin.
- `LorentzianMetric.TimeOrientation.minkowski_isTimelike_and_isFutureDirected_iff` : the
  future-directed timelike vectors are the interior of the future light cone.
- `LorentzianMetric.TimeOrientation.minkowski_isPastDirected_iff` : the past-directed vectors are
  the causal vectors with negative time component.

## iii. Table of contents

- A. The time orientation of the observers at rest
- B. Future-directed vectors
- C. Past-directed vectors

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (time orientations),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, the section on
  timecones (the two timecones of a Lorentz vector space). [ref: oneill1983semi]

-/

@[expose] public section

open Bundle Lorentz Lorentz.Vector

open scoped Manifold ContDiff

namespace GeneralRelativity

namespace LorentzianMetric

namespace TimeOrientation

variable {d : ℕ} {n : WithTop ℕ∞}

/-!

## A. The time orientation of the observers at rest

-/

variable (d n) in
/-- The time orientation of flat spacetime `SpaceTime d` given by the velocity of the observers at
rest, `basis (Sum.inl 0)` at every event. -/
noncomputable def minkowski : (LorentzianMetric.minkowski d n).TimeOrientation where
  toFun _ := basis (Sum.inl 0)
  continuous := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, SpaceTime d)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  isTimelike _ := minkowski_isTimelike_basis

/-- The vector field of the time orientation of flat spacetime is the velocity of the observer at
rest. -/
lemma minkowski_apply (x : SpaceTime d) : minkowski d n x = basis (Sum.inl 0) := rfl

/-!

## B. Future-directed vectors

-/

variable {x v : SpaceTime d}

/-- A tangent vector of flat spacetime is future-directed exactly when it is causal and its time
component is positive. -/
lemma minkowski_isFutureDirected_iff :
    (minkowski d n).IsFutureDirected (x := x) v ↔
      (LorentzianMetric.minkowski d n).IsCausal (x := x) v ∧ isFutureDirected v :=
  and_congr Iff.rfl minkowski_inner_basis_neg_iff

/-- A tangent vector of flat spacetime is future-directed exactly when it is a nonzero vector of
the causal future of the origin. -/
lemma minkowski_isFutureDirected_iff_ne_zero_and_causallyFollows :
    (minkowski d n).IsFutureDirected (x := x) v ↔ v ≠ 0 ∧ causallyFollows 0 v :=
  minkowski_mem_causalCone_iff

/-- A tangent vector of flat spacetime is timelike and future-directed exactly when it lies in the
interior of the future light cone. -/
lemma minkowski_isTimelike_and_isFutureDirected_iff :
    (LorentzianMetric.minkowski d n).IsTimelike (x := x) v ∧
      (minkowski d n).IsFutureDirected (x := x) v ↔ v ∈ interiorFutureLightCone 0 :=
  isTimelike_and_isFutureDirected_iff.trans minkowski_mem_timeCone_iff

/-!

## C. Past-directed vectors

-/

/-- A tangent vector of flat spacetime is past-directed exactly when it is causal and its time
component is negative. -/
lemma minkowski_isPastDirected_iff :
    (minkowski d n).IsPastDirected (x := x) v ↔
      (LorentzianMetric.minkowski d n).IsCausal (x := x) v ∧ isPastDirected v :=
  isPastDirected_iff.trans (and_congr Iff.rfl minkowski_inner_basis_pos_iff)

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
