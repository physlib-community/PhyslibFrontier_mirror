/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Sym.Sym2
/-!

# Feynman graphs

## i. Overview

After Feynman parametrisation, the integrand of a multi-loop Feynman integral is described by
two polynomials in the Feynman parameters, the Symanzik polynomials. They are read off from the
graph of the Feynman diagram, which has a vertex for each interaction and an internal edge for
each propagator.

In this module we define such a graph. An internal edge may start and end at the same vertex,
and several internal edges may join the same two vertices. The external lines and the masses of
the propagators enter only the second Symanzik polynomial, and are not part of the structure yet.

## ii. Key results

- `FeynmanGraph` : the vertices and internal edges of a Feynman diagram.

## iii. Table of contents

- A. Feynman graphs

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 2, the graph of a Feynman integral.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S2>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

/-!

## A. Feynman graphs

-/

/-- The graph of a Feynman diagram, with vertices labelled by `V` and internal edges labelled
by `E`. Each internal edge is a propagator joining two vertices. The two vertices may be equal,
and several internal edges may join the same two vertices. -/
@[ext]
structure FeynmanGraph (V E : Type*) where
  /-- The two vertices joined by each internal edge. -/
  ends : E → Sym2 V
