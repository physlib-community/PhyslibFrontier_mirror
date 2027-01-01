/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.Vibrations.CoupledOscillators.Ring.FrequencySq
public import PhyslibFrontier.QuantumMechanics.CCRSystem.CoupledModeDerivation
/-!

# Normal-mode operators of a quantum ring of oscillators

## i. Overview

For a ring of `N` oscillators labelled by `ZMod N`, the normal modes are the discrete Fourier
transforms of the positions and momenta. In a CCR system `A`, the position mode of wavenumber `k`
is the operator `A.fourierMode x k`. It is Mathlib's discrete Fourier transform `ZMod.dft` of the
operators `A (x j)`, which is the sum `∑ j, stdAddChar (-(j * k)) • A (x j)`. Here `x j` are the
position labels, and `stdAddChar (-(j * k))` is the phase `e^{-2πi jk/N}`. The momentum mode is
`A.fourierMode y k`, for the momentum labels `y j`. A mode is not self-adjoint. Its adjoint is
the mode of wavenumber `-k`.

Write `q_k = A.fourierMode x k` and `p_l = A.fourierMode y l`. With canonical labels, these modes
satisfy the canonical commutation relations of `N` decoupled oscillators, in the form
`[q_k, p_l] = iℏ N δ_{k+l,0}`. The energy of the ring decouples into these modes. Under the
Heisenberg time derivative of the symmetrically quantized energy, the position mode `q_k` obeys
the equation of motion of a harmonic oscillator with the classical squared frequency
`ringFrequencySq` of the mode, exactly at every nonzero `ℏ`. Its mean therefore obeys this
equation in the classical limit `ℏ → 0` for states whose mean positions and momenta approach
classical values.

## ii. Key results

- `CCRSystem.fourierMode` : the operator of one normal mode.
- `CCRSystem.star_fourierMode` : the adjoint of a normal mode is the mode of opposite wavenumber.
- `CCRSystem.fourierMode_commutator` : the commutator of a position mode with a momentum mode.
- `CCRSystem.coupledModeDerivation_ring_fourierMode_position` : the Heisenberg time derivative of
  a position mode.
- `CCRSystem.coupledModeDerivation_ring_fourierMode_momentum` : the Heisenberg time derivative of
  a momentum mode.
- `CCRSystem.coupledModeDerivation_twice_ring_fourierMode` : a normal mode is a harmonic
  oscillator.
- `CCRSystem.tendsto_coupledModeDerivation_twice_ring_fourierMode` : its classical limit.

## iii. Table of contents

- A. Normal-mode operators
- B. Commutation relations
- C. Heisenberg equations of a ring
- D. Classical limit

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21,
  pp. 86–87 (commutators and Poisson brackets). [ref: dirac_principles_1958]
* L. D. Landau and E. M. Lifshitz, Mechanics, 3rd ed., section 23 (oscillations of systems
  with more than one degree of freedom). [ref: landau_mechanics]

-/

@[expose] public section

namespace QuantumMechanics.CCRSystem

open Complex ClassicalMechanics CoupledOscillators ZMod

variable? {V : Type*} [WeylSystem.PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {N : ℕ} [NeZero N] {ω : LinearMap.BilinForm ℝ V}
  {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] {ℏ : ℝ}
  (A : CCRSystem (ℏ • ω) 𝒜) (x y : ZMod N → V)

/-!

## A. Normal-mode operators

-/

/-- The operator of the normal mode of wavenumber `k` of a ring of `N` oscillators, the discrete
Fourier transform of the field operators of the labels `x j`. -/
noncomputable def fourierMode (k : ZMod N) : 𝒜 :=
  ZMod.dft (fun j => A (x j)) k

lemma fourierMode_eq_dft (k : ZMod N) :
    A.fourierMode x k = ZMod.dft (fun j => A (x j)) k := rfl

lemma fourierMode_eq_sum (k : ZMod N) :
    A.fourierMode x k = ∑ j, stdAddChar (-(j * k)) • A (x j) :=
  ZMod.dft_apply _ _

/-- The adjoint of a normal-mode operator of a ring of oscillators is the normal-mode operator of
the opposite wavenumber. -/
lemma star_fourierMode [StarModule ℂ 𝒜] (k : ZMod N) :
    star (A.fourierMode x k) = A.fourierMode x (-k) := by
  simp only [fourierMode_eq_sum, star_sum, star_smul, star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg, neg_neg, AddChar.map_neg_eq_conj (stdAddChar : AddChar (ZMod N) ℂ) (j * k),
    Complex.star_def, Complex.conj_conj]

/-!

## B. Commutation relations

-/

/-- The position and momentum normal modes of a ring of oscillators with canonical labels obey the
canonical commutation relations, with each wavenumber paired with its opposite. -/
lemma fourierMode_commutator
    (hxy : ∀ i j, ω (x i) (y j) = if i = j then 1 else 0) (k l : ZMod N) :
    A.fourierMode x k * A.fourierMode y l - A.fourierMode y l * A.fourierMode x k =
      (I * ℏ * N * if k + l = 0 then 1 else 0) • (1 : 𝒜) := by
  have key (i j : ZMod N) : A (x i) * A (y j) - A (y j) * A (x i) =
      (I * ℏ * if i = j then 1 else 0 : ℂ) • (1 : 𝒜) := by
    rw [A.commutation_relation]
    by_cases h : i = j <;> simp [hxy, h]
  simp only [fourierMode_eq_sum, Finset.sum_mul_sum, smul_mul_smul_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  have : ∀ i j : ZMod N, (stdAddChar (-(i * k)) * stdAddChar (-(j * l))) • (A (x i) * A (y j)) -
      (stdAddChar (-(j * l)) * stdAddChar (-(i * k))) • (A (y j) * A (x i)) =
      (stdAddChar (-(i * k)) * stdAddChar (-(j * l)) * (I * ℏ * if i = j then 1 else 0)) •
        (1 : 𝒜) := by
    intro i j
    rw [mul_comm (stdAddChar (-(j * l))), ← smul_sub, key, smul_smul]
  simp only [this, ← Finset.sum_smul]
  congr 1
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc (i : ZMod N) : stdAddChar (-(i * k)) * stdAddChar (-(i * l)) =
      stdAddChar (i * -(k + l)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← Finset.sum_mul]
  simp only [hc, AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), neg_eq_zero, ZMod.card]
  split_ifs <;> push_cast <;> ring

/-!

## C. Heisenberg equations of a ring

-/

variable (m κ μ : ℝ) (hm : 0 < m)

/-- The Heisenberg time derivative of a position normal mode of a quantized ring of oscillators is
the momentum normal mode of the same wavenumber divided by the mass. -/
lemma coupledModeDerivation_ring_fourierMode_position (hω : ω.IsAlt) (hℏ : ℏ ≠ 0)
    (hxy : ∀ i j, ω (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, ω (x i) (x j) = 0) (k : ZMod N) :
    A.coupledModeDerivation (ring N m κ μ hm) x y (A.fourierMode x k) =
      ((m⁻¹ : ℝ) : ℂ) • A.fourierMode y k := by
  simp only [fourierMode_eq_sum, map_sum, _root_.map_smul,
    A.coupledModeDerivation_position _ x y hω hℏ hxy hxx, ring_m, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The Heisenberg time derivative of a momentum normal mode of a quantized ring of oscillators is
minus the mass times the squared normal-mode frequency times the position normal mode of the same
wavenumber. -/
lemma coupledModeDerivation_ring_fourierMode_momentum (hω : ω.IsAlt) (hℏ : ℏ ≠ 0)
    (hxy : ∀ i j, ω (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, ω (y i) (y j) = 0) (k : ZMod N) :
    A.coupledModeDerivation (ring N m κ μ hm) x y (A.fourierMode y k) =
      -((m * ringFrequencySq N m κ μ k : ℝ) : ℂ) • A.fourierMode x k := by
  simp only [fourierMode_eq_sum, map_sum, _root_.map_smul,
    A.coupledModeDerivation_momentum _ x y hω hℏ hxy hyy, Finset.smul_sum, smul_neg,
    Finset.sum_neg_distrib, neg_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← ring_sum_K_mul_stdAddChar N m κ μ hm i k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, (ring N m κ μ hm).K_comm]

/-- Each normal mode of a quantized ring of oscillators obeys the equation of motion of a harmonic
oscillator with the classical squared frequency of the mode. -/
lemma coupledModeDerivation_twice_ring_fourierMode (hω : ω.IsAlt) (hℏ : ℏ ≠ 0)
    (hxy : ∀ i j, ω (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, ω (x i) (x j) = 0) (hyy : ∀ i j, ω (y i) (y j) = 0) (k : ZMod N) :
    A.coupledModeDerivation (ring N m κ μ hm) x y
        (A.coupledModeDerivation (ring N m κ μ hm) x y (A.fourierMode x k)) =
      -((ringFrequencySq N m κ μ k : ℝ) : ℂ) • A.fourierMode x k := by
  rw [A.coupledModeDerivation_ring_fourierMode_position x y m κ μ hm hω hℏ hxy hxx,
    _root_.map_smul,
    A.coupledModeDerivation_ring_fourierMode_momentum x y m κ μ hm hω hℏ hxy hyy, smul_smul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

/-!

## D. Classical limit

The algebra can vary with the Planck parameter. Only linearity of the expectation functional and
convergence of the mean positions as `ℏ → 0` are needed.

-/

open Filter Topology ScalarField MeasureTheory
open scoped SchwartzMap

variable {B : ℝ → Type*} [∀ t, Ring (B t)] [∀ t, StarRing (B t)] [∀ t, Algebra ℂ (B t)]
  (E : ∀ t, B t →ₗ[ℂ] ℂ)

/-- As the Planck parameter tends to zero, when the means of the smeared position fields of a ring
of oscillators approach their classical values, the mean second Heisenberg time derivative of a
position normal mode approaches minus the classical squared frequency times the classical normal
mode. -/
lemma tendsto_coupledModeDerivation_twice_ring_fourierMode {d : ℕ}
    (F : ∀ t : ℝ, CCRSystem (t • ScalarField.symplecticForm d) (B t))
    (x y : ZMod N → 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))
    (hxy : ∀ i j, symplecticForm d (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, symplecticForm d (x i) (x j) = 0)
    (hyy : ∀ i j, symplecticForm d (y i) (y j) = 0)
    (π φ : Space d →₂[volume] ℝ)
    (hx : ∀ i,
      Tendsto (fun t => E t (F t (x i))) (𝓝[≠] 0) (𝓝 (smearedField (x i) π φ : ℂ)))
    (k : ZMod N) :
    Tendsto (fun t => E t ((F t).coupledModeDerivation (ring N m κ μ hm) x y
        ((F t).coupledModeDerivation (ring N m κ μ hm) x y ((F t).fourierMode x k))))
      (𝓝[≠] 0) (𝓝 (-((ringFrequencySq N m κ μ k : ℝ) : ℂ) *
        ZMod.dft (fun j => (smearedField (x j) π φ : ℂ)) k)) := by
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      -((ringFrequencySq N m κ μ k : ℝ) : ℂ) *
        ∑ j, stdAddChar (-(j * k)) * E t (F t (x j)) =
      E t ((F t).coupledModeDerivation (ring N m κ μ hm) x y
        ((F t).coupledModeDerivation (ring N m κ μ hm) x y ((F t).fourierMode x k))) :=
    eventually_nhdsWithin_of_forall fun t ht => by
      rw [(F t).coupledModeDerivation_twice_ring_fourierMode x y m κ μ hm
        (symplecticForm_isAlt d) ht hxy hxx hyy k]
      simp [fourierMode_eq_sum, map_sum, Finset.mul_sum]
  refine Tendsto.congr' hev ?_
  simp only [ZMod.dft_apply, smul_eq_mul]
  exact (tendsto_finsetSum Finset.univ fun j _ => (hx j).const_mul _).const_mul _

end QuantumMechanics.CCRSystem
