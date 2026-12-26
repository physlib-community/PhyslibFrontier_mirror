/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# Kinematics of a Feynman graph

## i. Overview

A Feynman graph records only the combinatorial incidence of internal edges on vertices. Evaluating
a Feynman integral also requires the kinematic data attached to the graph: the external momentum
flowing into each vertex and the mass of each internal propagator.

In this module we define `FeynmanGraph.Kinematics`, a structure extending `FeynmanGraph` with
external momenta and internal masses. Later modules build the cut momentum squared of a spanning
2-forest and the second Symanzik polynomial on top of this structure.

## ii. Key results

- `FeynmanGraph.Kinematics` : a Feynman graph equipped with external momenta at its vertices and
  masses on its internal edges.

## iii. Table of contents

- A. Feynman graph kinematics

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 2, external momenta and internal masses
  of a scalar Feynman graph.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S2>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph

/-!

## A. Feynman graph kinematics

-/

/-- A Feynman graph equipped with external momenta flowing into its vertices and masses on its
internal propagators. -/
structure Kinematics (V E : Type*) (d : ℕ) extends FeynmanGraph V E where
  /-- The external momentum flowing into each vertex. -/
  externalMomentum : V → Lorentz.Vector d
  /-- The mass of each internal propagator. -/
  mass : E → ℝ

end FeynmanGraph
