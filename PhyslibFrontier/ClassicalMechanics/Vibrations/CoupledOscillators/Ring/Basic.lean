/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PhyslibFrontier.ClassicalMechanics.Vibrations.CoupledOscillators.ModeHamiltonian
/-!

# A ring of coupled oscillators

## i. Overview

A ring of `N` identical oscillators of mass `m`, each joined to its two neighbours by springs of
constant `κ` and anchored to its equilibrium position by a spring of constant `μ`. The
oscillators are labelled by `ZMod N`, so the last is a neighbour of the first. This is the
lattice discretization of a scalar field on a circle. The restoring force on an oscillator is
the lattice Laplacian of the displacements plus a mass term from the anchoring spring.

## ii. Key results

- `ClassicalMechanics.CoupledOscillators.ring` : the masses and stiffness matrix of the ring.
- `ClassicalMechanics.CoupledOscillators.ring_sum_K_smul` : the restoring force on one
  oscillator.
- `ClassicalMechanics.CoupledOscillators.poissonBracket_smearedField_momentum_ring` : the
  Hamiltonian rate of the momentum of canonical field modes of a ring.

## iii. Table of contents

- A. The ring
- B. Restoring force
- C. Canonical field modes of a ring

## iv. References

* L. D. Landau and E. M. Lifshitz, Mechanics, 3rd ed., section 23 (oscillations of systems
  with more than one degree of freedom). [ref: landau_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.CoupledOscillators

/-!

## A. The ring

-/

/-- A ring of `N` oscillators of mass `m` with nearest-neighbour spring constant `κ` and
anchoring spring constant `μ`. The stiffness matrix has `2 * κ + μ` on the diagonal and `-κ`
between neighbours. -/
def ring (N : ℕ) (m κ μ : ℝ) (hm : 0 < m) : CoupledOscillators (ZMod N) where
  m _ := m
  K i j := (if i = j then 2 * κ + μ else 0) - (if i + 1 = j then κ else 0) -
    (if j + 1 = i then κ else 0)
  m_pos _ := hm
  K_isSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [eq_comm (a := j), sub_right_comm]

@[simp]
lemma ring_m (N : ℕ) (m κ μ : ℝ) (hm : 0 < m) (i : ZMod N) : (ring N m κ μ hm).m i = m := rfl

lemma ring_K (N : ℕ) (m κ μ : ℝ) (hm : 0 < m) (i j : ZMod N) :
    (ring N m κ μ hm).K i j =
      (if i = j then 2 * κ + μ else 0) - (if i + 1 = j then κ else 0) -
        (if j + 1 = i then κ else 0) := rfl

variable (N : ℕ) [NeZero N] (m κ μ : ℝ) (hm : 0 < m)

/-!

## B. Restoring force

-/

/-- The stiffness matrix of a ring of coupled oscillators applied to displacements gives minus
the restoring force on one oscillator from its two neighbours and its anchoring spring. -/
lemma ring_sum_K_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (f : ZMod N → M)
    (k : ZMod N) :
    ∑ j, (ring N m κ μ hm).K k j • f j = (2 * κ + μ) • f k - κ • f (k + 1) - κ • f (k - 1) := by
  simp only [ring_K, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  congr 2
  rw [Finset.sum_eq_single (k - 1)]
  · simp
  · intro j _ hj
    have : ¬ j + 1 = k := fun h => hj (by rw [← h]; simp)
    simp [this]
  · simp

lemma ring_sum_K_mul (f : ZMod N → ℝ) (k : ZMod N) :
    ∑ j, (ring N m κ μ hm).K k j * f j = (2 * κ + μ) * f k - κ * f (k + 1) - κ * f (k - 1) :=
  ring_sum_K_smul N m κ μ hm f k

/-!

## C. Canonical field modes of a ring

-/

open MeasureTheory ScalarField
open scoped SchwartzMap

variable {d : ℕ} (x y : ZMod N → 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ)

/-- The Hamiltonian rate of the field momentum of a canonical mode of a ring of coupled
oscillators is the restoring force from its neighbouring modes and its anchoring spring. -/
lemma poissonBracket_smearedField_momentum_ring
    (hxy : ∀ i j, symplecticForm d (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, symplecticForm d (y i) (y j) = 0) (k : ZMod N) :
    poissonBracket (smearedField (y k))
        (((ring N m κ μ hm).modeHamiltonian x y).evaluate smearedField) π φ =
      -((2 * κ + μ) * smearedField (x k) π φ - κ * smearedField (x (k + 1)) π φ -
        κ * smearedField (x (k - 1)) π φ) := by
  rw [poissonBracket_smearedField_momentum_modeHamiltonian _ x y π φ hxy hyy k,
    ring_sum_K_mul]

end ClassicalMechanics.CoupledOscillators
