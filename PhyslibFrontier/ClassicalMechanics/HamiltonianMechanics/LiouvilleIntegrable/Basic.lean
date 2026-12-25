/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
/-!

# Liouville integrable systems

## i. Overview

A Hamiltonian system is Liouville integrable when it has as many independent conserved quantities
in involution as degrees of freedom. A conserved quantity is an observable whose Poisson bracket
with the Hamiltonian vanishes. The conserved quantities are in involution when the Poisson bracket
of any two of them vanishes. They are independent when their phase-space gradients are linearly
independent.

Independence usually fails at some states. For the harmonic oscillator, the gradient of the energy
vanishes at the equilibrium. The conditions are therefore asked on an open dense domain of phase
space, so that they hold arbitrarily close to every state.

The Hamiltonian need not be one of the conserved quantities. For uncoupled oscillators, the
conserved quantities are the energies of the single oscillators, and the Hamiltonian is their sum.

Positions and momenta take values in `EuclideanSpace ℝ ι`, so the degrees of freedom are labelled
by `ι`, and so are the conserved quantities. As in `ClassicalMechanics.poissonBracket`,
phase-space functions are read as `f p q`, with the momentum `p` first and the position `q`
second.

## ii. Key results

- `ClassicalMechanics.LiouvilleIntegrableOn` : a Liouville integrable system, for a Hamiltonian
  on an open dense domain of phase space.
- `ClassicalMechanics.LiouvilleIntegrableOn.deriv_conservedQuantity_eq_zero` : each conserved
  quantity has zero time derivative along a solution of Hamilton's equations.
- `ClassicalMechanics.LiouvilleIntegrableOn.conservedQuantity_eq_along_trajectory` : each
  conserved quantity takes the same value at any two times of a trajectory.
- `ClassicalMechanics.LiouvilleIntegrableOn.ofOneDegreeOfFreedom` : a system with one degree of
  freedom is Liouville integrable where its Hamiltonian is not stationary.

## iii. Table of contents

- A. Liouville integrable systems
- B. Conservation along Hamiltonian trajectories
- C. Smaller domains
- D. One degree of freedom

## iv. References

* A. Torrielli, Lectures on Classical Integrability, Section 2.1 (Liouville integrability,
  equation (2.3)). <https://ar5iv.labs.arxiv.org/html/1606.02946#S2.SS1>.
  [ref: torrielli2016integrability]
* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., Section 49 (integrable
  systems). [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace Time
open scoped ContDiff

variable {ι : Type} [Fintype ι]

/-!

## A. Liouville integrable systems

-/

/-- A Liouville integrable system, for a Hamiltonian `H` on an open dense domain `U` of the phase
space of positions and momenta in `EuclideanSpace ℝ ι`. It has one conserved quantity for each
degree of freedom. On the domain, the conserved quantities Poisson-commute with the Hamiltonian
and with each other, and their phase-space gradients are linearly independent. -/
structure LiouvilleIntegrableOn (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (U : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) where
  /-- The domain is open in phase space. -/
  isOpen_domain : IsOpen U
  /-- The domain is dense in phase space. -/
  dense_domain : Dense U
  /-- The Hamiltonian is smooth on the domain. -/
  contDiffOn_hamiltonian : ContDiffOn ℝ ∞ (Function.uncurry H) U
  /-- The conserved quantities, one for each degree of freedom. -/
  conservedQuantity : ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ
  /-- The conserved quantities are smooth on the domain. -/
  contDiffOn_conservedQuantity : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (conservedQuantity i)) U
  /-- Each conserved quantity Poisson-commutes with the Hamiltonian on the domain. -/
  poissonBracket_conservedQuantity_hamiltonian : ∀ i p q, (p, q) ∈ U →
    poissonBracket (conservedQuantity i) H p q = 0
  /-- The conserved quantities are in involution on the domain. -/
  poissonBracket_conservedQuantity_conservedQuantity : ∀ i j p q, (p, q) ∈ U →
    poissonBracket (conservedQuantity i) (conservedQuantity j) p q = 0
  /-- The conserved quantities are independent on the domain. Their phase-space gradients, made of
  the gradient in the momentum and the gradient in the position, are linearly independent. -/
  linearIndependent_gradient_conservedQuantity : ∀ p q, (p, q) ∈ U → LinearIndependent ℝ
    (fun i => (gradient (fun p' => conservedQuantity i p' q) p,
      gradient (fun q' => conservedQuantity i p q') q))

namespace LiouvilleIntegrableOn

variable {H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
  {U : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (S : LiouvilleIntegrableOn H U)

/-- Each conserved quantity is differentiable at every state of the domain. -/
lemma differentiableAt_conservedQuantity (i : ι) {p q : EuclideanSpace ℝ ι} (hU : (p, q) ∈ U) :
    DifferentiableAt ℝ (Function.uncurry (S.conservedQuantity i)) (p, q) :=
  ((S.contDiffOn_conservedQuantity i).contDiffAt (S.isOpen_domain.mem_nhds hU)).differentiableAt
    (by simp)

/-- The Hamiltonian Poisson-commutes with each conserved quantity on the domain. -/
lemma poissonBracket_hamiltonian_conservedQuantity (i : ι) {p q : EuclideanSpace ℝ ι}
    (hU : (p, q) ∈ U) : poissonBracket H (S.conservedQuantity i) p q = 0 := by
  rw [poissonBracket_antisymm, S.poissonBracket_conservedQuantity_hamiltonian i p q hU, neg_zero]

/-- No conserved quantity is stationary at a state of the domain. -/
lemma gradient_conservedQuantity_ne_zero (i : ι) {p q : EuclideanSpace ℝ ι} (hU : (p, q) ∈ U) :
    (gradient (fun p' => S.conservedQuantity i p' q) p,
      gradient (fun q' => S.conservedQuantity i p q') q) ≠ 0 :=
  (S.linearIndependent_gradient_conservedQuantity p q hU).ne_zero i

/-!

## B. Conservation along Hamiltonian trajectories

-/

/-- Each conserved quantity of a Liouville integrable system has zero time derivative along a
solution of Hamilton's equations, at any time when the state lies in the domain. -/
lemma deriv_conservedQuantity_eq_zero (i : ι) (p q : Time → EuclideanSpace ℝ ι) (t : Time)
    (heq : hamiltonEqOp (fun _ => H) p q = 0) (hp : DifferentiableAt ℝ p t)
    (hq : DifferentiableAt ℝ q t) (hU : (p t, q t) ∈ U) :
    ∂ₜ (fun t => S.conservedQuantity i (p t) (q t)) t = 0 := by
  rw [deriv_comp_eq_poissonBracket (fun _ => H) p q _ t heq hp hq
    (S.differentiableAt_conservedQuantity i hU)]
  exact S.poissonBracket_conservedQuantity_hamiltonian i _ _ hU

/-- Each conserved quantity of a Liouville integrable system takes the same value at any two times
in an interval where the trajectory satisfies Hamilton's equations and stays in the domain. -/
lemma conservedQuantity_eq_along_trajectory (i : ι) {p q : ℝ → EuclideanSpace ℝ ι} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, HasDerivAt p (-gradient (fun q' => H (p t) q') (q t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (gradient (fun p' => H p' (q t)) (p t)) t)
    (hU : ∀ t ∈ s, (p t, q t) ∈ U) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    S.conservedQuantity i (p t₁) (q t₁) = S.conservedQuantity i (p t₂) (q t₂) :=
  observable_eq_of_poissonBracket_eq_zero (fun _ => H) hs hp hq _
    (fun t ht => S.differentiableAt_conservedQuantity i (hU t ht))
    (fun t ht => S.poissonBracket_conservedQuantity_hamiltonian i _ _ (hU t ht)) h₁ h₂

/-!

## C. Smaller domains

-/

/-- A Liouville integrable system is also Liouville integrable on any smaller open dense domain,
with the same conserved quantities. -/
def mono {V : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hV : IsOpen V) (hVdense : Dense V)
    (hVU : V ⊆ U) : LiouvilleIntegrableOn H V where
  isOpen_domain := hV
  dense_domain := hVdense
  contDiffOn_hamiltonian := S.contDiffOn_hamiltonian.mono hVU
  conservedQuantity := S.conservedQuantity
  contDiffOn_conservedQuantity i := (S.contDiffOn_conservedQuantity i).mono hVU
  poissonBracket_conservedQuantity_hamiltonian i p q h :=
    S.poissonBracket_conservedQuantity_hamiltonian i p q (hVU h)
  poissonBracket_conservedQuantity_conservedQuantity i j p q h :=
    S.poissonBracket_conservedQuantity_conservedQuantity i j p q (hVU h)
  linearIndependent_gradient_conservedQuantity p q h :=
    S.linearIndependent_gradient_conservedQuantity p q (hVU h)

@[simp]
lemma mono_conservedQuantity {V : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hV : IsOpen V)
    (hVdense : Dense V) (hVU : V ⊆ U) :
    (S.mono hV hVdense hVU).conservedQuantity = S.conservedQuantity := rfl

/-!

## D. One degree of freedom

With one degree of freedom, the Hamiltonian is the only conserved quantity needed. It is in
involution with itself, and it is independent where its phase-space gradient does not vanish.

-/

/-- A Hamiltonian system with one degree of freedom is Liouville integrable, with the Hamiltonian
as its conserved quantity, on any open dense domain where the Hamiltonian is smooth and not
stationary. -/
def ofOneDegreeOfFreedom [Unique ι] (hU : IsOpen U) (hUdense : Dense U)
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H) U)
    (hgradient : ∀ p q, (p, q) ∈ U →
      (gradient (fun p' => H p' q) p, gradient (fun q' => H p q') q) ≠ 0) :
    LiouvilleIntegrableOn H U where
  isOpen_domain := hU
  dense_domain := hUdense
  contDiffOn_hamiltonian := hH
  conservedQuantity _ := H
  contDiffOn_conservedQuantity _ := hH
  poissonBracket_conservedQuantity_hamiltonian _ p q _ := poissonBracket_self H p q
  poissonBracket_conservedQuantity_conservedQuantity _ _ p q _ := poissonBracket_self H p q
  linearIndependent_gradient_conservedQuantity p q h :=
    linearIndependent_unique_iff.mpr (hgradient p q h)

@[simp]
lemma ofOneDegreeOfFreedom_conservedQuantity [Unique ι] (hU : IsOpen U) (hUdense : Dense U)
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H) U)
    (hgradient : ∀ p q, (p, q) ∈ U →
      (gradient (fun p' => H p' q) p, gradient (fun q' => H p q') q) ≠ 0) (i : ι) :
    (ofOneDegreeOfFreedom hU hUdense hH hgradient).conservedQuantity i = H := rfl

end LiouvilleIntegrableOn

end ClassicalMechanics
