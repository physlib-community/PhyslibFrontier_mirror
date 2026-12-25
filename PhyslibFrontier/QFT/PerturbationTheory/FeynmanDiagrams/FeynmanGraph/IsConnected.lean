/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.ToSimpleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
/-!

# Connected Feynman graphs

## i. Overview

A Feynman graph is connected when it has a vertex and any two of its vertices are joined by a
chain of internal edges. The connected Feynman diagrams give the connected scattering
amplitudes, and the first Symanzik polynomial is nonzero exactly for connected Feynman graphs.
In this module we define when a Feynman graph is connected.

## ii. Key results

- `FeynmanGraph.IsConnected` : the Feynman graph has a vertex, and any two vertices are joined
  by a chain of internal edges.

## iii. Table of contents

- A. Connected Feynman graphs

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, connected graphs.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph

variable {V E : Type*} {G : FeynmanGraph V E}

/-!

## A. Connected Feynman graphs

-/

variable (G) in
/-- A Feynman graph is connected when it has a vertex and any two vertices are joined by a
chain of internal edges. -/
def IsConnected : Prop := (G.toSimpleGraph Set.univ).Connected

/-- A Feynman graph is connected exactly when the simple graph formed by all of its internal
edges is connected. -/
lemma isConnected_iff : G.IsConnected ↔ (G.toSimpleGraph Set.univ).Connected := Iff.rfl

/-- A Feynman graph is connected if a set of its internal edges already joins all the
vertices. -/
lemma IsConnected.of_toSimpleGraph_connected {T : Set E} (h : (G.toSimpleGraph T).Connected) :
    G.IsConnected :=
  h.mono (G.toSimpleGraph_mono (Set.subset_univ T))

end FeynmanGraph
