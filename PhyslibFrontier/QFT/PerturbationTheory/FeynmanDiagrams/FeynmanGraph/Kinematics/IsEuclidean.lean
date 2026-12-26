/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.TwoForestMomentumSquared
/-!

# The Euclidean region of a Feynman graph

## i. Overview

The Euclidean region of a Feynman integral is the kinematic region in which no momentum invariant
across a cut of the graph becomes timelike. In this region every spanning 2-forest has nonpositive
cut momentum squared, so both the massless and full second Symanzik polynomials are nonnegative
inside the Feynman parameter integration region.

In this module we define `FeynmanGraph.Kinematics.IsEuclidean`, the predicate stating that every
spanning 2-forest of a Feynman graph has nonpositive cut momentum squared.

## ii. Key results

- `FeynmanGraph.Kinematics.IsEuclidean` : the external momenta lie in the Euclidean region, where
  every spanning 2-forest has nonpositive cut momentum squared.

## iii. Table of contents

- A. The Euclidean region

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 3, the Euclidean region of a Feynman
  integral.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S3>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} {K : Kinematics V E d}

/-!

## A. The Euclidean region

-/

variable (K) in
/-- The external momenta of a Feynman graph lie in the Euclidean region when the cut momentum
squared of every spanning 2-forest is nonpositive. -/
def IsEuclidean [Fintype V] : Prop :=
  ∀ F : Set E, K.IsSpanningTwoForest F → K.twoForestMomentumSquared F ≤ 0

end FeynmanGraph.Kinematics
