/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.HypercubicGraph
public import Mathlib.Combinatorics.SimpleGraph.Basic
/-!

# Bonds of the square lattice sharing a plaquette

## i. Overview

A plaquette of the square lattice is an elementary square, made of four bonds. Two bonds are
joined here when they are sides of the same plaquette. A domain wall of a two-dimensional spin
system is a set of bonds which is connected in this sense.

## ii. Key results

- `Crystal.squarePlaquetteBonds` : the four sides of a plaquette.
- `Crystal.squarePlaquetteGraph` : bonds sharing a plaquette.

## iii. Table of contents

- A. Plaquettes
- B. The graph of bonds

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

/-! ## A. Plaquettes -/

/-- The four sides of the plaquette whose lower left corner is the site `p`. -/
def squarePlaquetteBonds (p : (bravais 2).Site) : Finset (Sym2 (bravais 2).Site) :=
  Finset.univ.image fun q : Fin 2 × Fin 2 =>
    latticeBond ((Pi.single q.1.rev (q.2 : ℤ) : Fin 2 → ℤ) +ᵥ p) q.1

/-- The bonds leaving the lower left corner of a plaquette are sides of it. -/
lemma latticeBond_mem_squarePlaquetteBonds (p : (bravais 2).Site) (j : Fin 2) :
    latticeBond p j ∈ squarePlaquetteBonds p :=
  Finset.mem_image.2 ⟨(j, 0), Finset.mem_univ _, by simp⟩

/-- The two bonds opposite the lower left corner of a plaquette are sides of it. -/
lemma latticeBond_vadd_mem_squarePlaquetteBonds (p : (bravais 2).Site) (j : Fin 2) :
    latticeBond ((Pi.single j.rev 1 : Fin 2 → ℤ) +ᵥ p) j ∈ squarePlaquetteBonds p :=
  Finset.mem_image.2 ⟨(j, 1), Finset.mem_univ _, rfl⟩

/-! ## B. The graph of bonds -/

/-- The graph joining two different bonds of the square lattice which are sides of a common
plaquette. -/
def squarePlaquetteGraph : SimpleGraph (Sym2 (bravais 2).Site) :=
  .fromRel fun e e' => ∃ p, e ∈ squarePlaquetteBonds p ∧ e' ∈ squarePlaquetteBonds p

/-- Two bonds of the square lattice are joined in the plaquette graph exactly when they are
different sides of a common plaquette. -/
lemma squarePlaquetteGraph_adj {e e' : Sym2 (bravais 2).Site} :
    squarePlaquetteGraph.Adj e e' ↔
      e ≠ e' ∧ ∃ p, e ∈ squarePlaquetteBonds p ∧ e' ∈ squarePlaquetteBonds p := by
  simp only [squarePlaquetteGraph, SimpleGraph.fromRel_adj,
    and_comm (a := e' ∈ squarePlaquetteBonds _), or_self]

end Physlib.CondensedMatter.Crystal
