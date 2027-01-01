/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.Basic
/-!

# Edges of the planar surface code lattice

## i. Overview

The planar surface code puts one qubit on every edge of a square patch of lattice, whose
vertices form `n` columns and `n + 1` rows. The horizontal edge `(a, b)` lies in row `b` and
meets the vertex in column `x` exactly when `a = x.castSucc` or `a = x.succ`. Interior
horizontal edges meet two vertices. Those with `a = 0` or `a = Fin.last n` stick out of the
patch, so the left and right boundaries are rough. The vertical edge `(x, b)` lies in column
`x` and joins the rows `b.castSucc` and `b.succ`, so the top and bottom boundaries are smooth.

This is Figure 7 of the reference with side length `n + 1`, turned through 90 degrees.

Exchanging the two coordinates keeps horizontal edges horizontal and vertical edges vertical, but
exchanges vertices with faces and rows with columns. It passes from the lattice to its dual, so
it turns the pattern of a vertex check into that of a face check. The change from X to Z
operators is made separately, when the patterns are used.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.SurfaceEdge` : the edges of the patch.
- `PauliGroup.CalderbankShorSteaneCode.SurfaceEdge.sum_eq` : sums over the edges.
- `PauliGroup.CalderbankShorSteaneCode.SurfaceEdge.transpose` : exchange of the two coordinates.

## iii. Table of contents

- A. Edges
- B. Exchange of the coordinates

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section III.A and Figure 7,
  pp. 24–27, <https://arxiv.org/pdf/1302.3428#page=24>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

variable {n : ℕ}

/-!

## A. Edges

-/

/-- The edges of the planar surface code lattice with `n + 1` qubits along each boundary. For
`n = 0` there is a single edge, which meets no vertex and bounds no face. -/
inductive SurfaceEdge (n : ℕ) : Type
  /-- The horizontal edge at position `a` in row `b`. -/
  | horizontal (a b : Fin (n + 1))
  /-- The vertical edge in vertex column `x` between the rows `b.castSucc` and `b.succ`. -/
  | vertical (x b : Fin n)
  deriving DecidableEq

namespace SurfaceEdge

/-- The edges of the planar surface code lattice as pairs of coordinates. -/
def equivSum : SurfaceEdge n ≃ Fin (n + 1) × Fin (n + 1) ⊕ Fin n × Fin n where
  toFun
    | horizontal a b => .inl (a, b)
    | vertical x b => .inr (x, b)
  invFun
    | .inl (a, b) => horizontal a b
    | .inr (x, b) => vertical x b
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with _ | _ <;> rfl

instance : Fintype (SurfaceEdge n) := Fintype.ofEquiv _ equivSum.symm

/-- A sum over the edges of the planar surface code lattice splits into the horizontal and the
vertical ones. -/
lemma sum_eq {M : Type*} [AddCommMonoid M] (f : SurfaceEdge n → M) :
    ∑ e, f e = ∑ a, ∑ b, f (horizontal a b) + ∑ x, ∑ b, f (vertical x b) := by
  rw [← equivSum.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- The planar surface code with `n + 1` qubits along each boundary has `(n + 1) ^ 2 + n ^ 2`
qubits. -/
lemma card_eq : Fintype.card (SurfaceEdge n) = (n + 1) ^ 2 + n ^ 2 := by
  simp [Fintype.card_congr equivSum, sq]

/-!

## B. Exchange of the coordinates

-/

/-- The exchange of the two coordinates of every edge of the planar surface code lattice. -/
def transpose (n : ℕ) : Equiv.Perm (SurfaceEdge n) :=
  Function.Involutive.toPerm
    (fun
      | .horizontal a b => .horizontal b a
      | .vertical a b => .vertical b a)
    (by rintro (_ | _) <;> rfl)

/-- Exchanging the two coordinates of every edge of the planar surface code lattice twice
returns each edge to itself. -/
lemma transpose_symm : (transpose n).symm = transpose n := rfl

end SurfaceEdge

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
