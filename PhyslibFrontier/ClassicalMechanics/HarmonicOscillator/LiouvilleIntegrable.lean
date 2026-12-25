/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.LiouvilleIntegrable.LevelSet
/-!

# Liouville integrability of the harmonic oscillator

## i. Overview

The harmonic oscillator has one degree of freedom, so it needs a single conserved quantity to be
Liouville integrable. That conserved quantity is its Hamiltonian, the energy.

The Hamiltonian is stationary only at the equilibrium, where the momentum and the displacement
both vanish. The harmonic oscillator is therefore Liouville integrable on the phase space with the
equilibrium removed.

Its level sets are the curves of constant energy in phase space, the ellipses around the
equilibrium. The oscillator stays on the ellipse on which it starts.

The Hamiltonian `HarmonicOscillator.hamiltonian` takes a time as its first argument, on which it
does not depend. As in `ClassicalMechanics.poissonBracket`, phase-space functions are read with
the momentum `p` first and the position `q` second.

## ii. Key results

- `ClassicalMechanics.HarmonicOscillator.gradient_hamiltonian_eq_zero_iff` : the Hamiltonian is
  stationary only at the equilibrium.
- `ClassicalMechanics.HarmonicOscillator.liouvilleIntegrable` : the harmonic oscillator is
  Liouville integrable away from the equilibrium.
- `ClassicalMechanics.HarmonicOscillator.mem_liouvilleIntegrable_levelSet_iff` : the level sets
  of the harmonic oscillator are its curves of constant energy, without the equilibrium.

## iii. Table of contents

- A. Stationary states of the Hamiltonian
- B. Liouville integrability
- C. Level sets

## iv. References

* A. Torrielli, Lectures on Classical Integrability, Section 2.2 (the harmonic oscillator,
  equation (2.23), and its level sets of constant energy, described just after it).
  <https://ar5iv.labs.arxiv.org/html/1606.02946#S2.SS2>.
  [ref: torrielli2016integrability]

-/

@[expose] public section

namespace ClassicalMechanics.HarmonicOscillator

open InnerProductSpace
open scoped ContDiff

variable (S : HarmonicOscillator)

/-!

## A. Stationary states of the Hamiltonian

-/

/-- The Hamiltonian of the harmonic oscillator is stationary exactly at the equilibrium, where the
momentum and the displacement both vanish. -/
lemma gradient_hamiltonian_eq_zero_iff (t : Time) (p q : EuclideanSpace ℝ (Fin 1)) :
    (gradient (fun p' => S.hamiltonian t p' q) p, gradient (fun q' => S.hamiltonian t p q') q) = 0
      ↔ (p, q) = 0 := by
  simp [Prod.mk_eq_zero, S.gradient_hamiltonian_momentum_eq t q p,
    S.gradient_hamiltonian_position_eq t q p]

/-!

## B. Liouville integrability

-/

/-- The harmonic oscillator is Liouville integrable away from the equilibrium, with its
Hamiltonian as the conserved quantity. -/
noncomputable def liouvilleIntegrable (t : Time) :
    LiouvilleIntegrableOn (S.hamiltonian t) {0}ᶜ :=
  LiouvilleIntegrableOn.ofOneDegreeOfFreedom isOpen_compl_singleton (dense_compl_singleton 0)
    (by rw [hamiltonian_eq]; fun_prop)
    (fun p q h => (S.gradient_hamiltonian_eq_zero_iff t p q).not.mpr h)

/-- The conserved quantity of the harmonic oscillator is its Hamiltonian. -/
@[simp]
lemma liouvilleIntegrable_conservedQuantity (t : Time) (i : Fin 1) :
    (S.liouvilleIntegrable t).conservedQuantity i = S.hamiltonian t := rfl

/-!

## C. Level sets

-/

/-- A state of the harmonic oscillator is on a level set exactly when it is not the equilibrium
and has the prescribed energy. -/
lemma mem_liouvilleIntegrable_levelSet_iff (t : Time) (c : Fin 1 → ℝ)
    (p q : EuclideanSpace ℝ (Fin 1)) :
    (p, q) ∈ (S.liouvilleIntegrable t).levelSet c ↔ (p, q) ≠ 0 ∧ S.hamiltonian t p q = c 0 :=
  LiouvilleIntegrableOn.mem_ofOneDegreeOfFreedom_levelSet_iff _ _ _ _ c p q

end ClassicalMechanics.HarmonicOscillator
