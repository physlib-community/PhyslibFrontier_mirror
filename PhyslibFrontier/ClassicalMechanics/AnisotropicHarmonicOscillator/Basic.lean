/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
public import Physlib.ClassicalMechanics.PointParticle.Potential
/-!

# The anisotropic harmonic oscillator

## i. Overview

The anisotropic harmonic oscillator is a particle held by a spring along each axis of space. The
spring constant may differ from axis to axis. The motions along different axes do not influence
each other, so each axis is a harmonic oscillator of its own.

The energy of the motion along one axis is the sum of the kinetic and potential energies of that
axis. The oscillator is a particle in the potential energy of its springs, so its Hamiltonian is
that of Physlib's `ParticleInPotential`. It is the sum of the axis energies. Each axis energy
Poisson-commutes with the Hamiltonian, so each is conserved, and not only their sum.

As in `ClassicalMechanics.poissonBracket`, phase-space functions are read as `f p q`, with the
momentum `p` first and the position `q` second.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator` : the mass of the particle and the spring
  constant of each axis.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.axisEnergy` : the energy of the motion along
  one axis.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.toParticleInPotential` : the oscillator as a
  particle in the potential energy of its springs.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.hamiltonian` : the Hamiltonian of this
  particle.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.hamiltonian_eq_sum_axisEnergy` : the
  Hamiltonian is the sum of the axis energies.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.poissonBracket_axisEnergy_axisEnergy` and
  `ClassicalMechanics.AnisotropicHarmonicOscillator.poissonBracket_axisEnergy_hamiltonian` : the
  axis energies Poisson-commute with each other and with the Hamiltonian.

## iii. Table of contents

- A. The system
- B. The energy of an axis
- C. The Hamiltonian
- D. Gradients
- E. Poisson brackets

## iv. References

* A. Torrielli, Lectures on Classical Integrability, Section 2.2 (the anisotropic oscillator with
  unit mass, equation (2.17)). <https://ar5iv.labs.arxiv.org/html/1606.02946#S2.SS2>.
  [ref: torrielli2016integrability]

-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace

/-!

## A. The system

-/

/-- An anisotropic harmonic oscillator, a particle held by a spring along each axis of space. The
axes are labelled by `ι`. -/
structure AnisotropicHarmonicOscillator (ι : Type) where
  /-- The mass of the particle. -/
  m : ℝ
  /-- The spring constant of each axis. -/
  k : ι → ℝ
  /-- The mass is positive. -/
  m_pos : 0 < m
  /-- The spring constant of each axis is positive. -/
  k_pos : ∀ i, 0 < k i

namespace AnisotropicHarmonicOscillator

variable {ι : Type} (S : AnisotropicHarmonicOscillator ι)

@[simp]
lemma m_ne_zero : S.m ≠ 0 := S.m_pos.ne'

@[simp]
lemma k_ne_zero (i : ι) : S.k i ≠ 0 := (S.k_pos i).ne'

/-- The square `2 * m * c` of the momentum amplitude of a motion with positive energy `c` is
positive, where `m` is the mass. -/
lemma two_mul_m_mul_pos {c : ℝ} (hc : 0 < c) : 0 < 2 * S.m * c :=
  mul_pos (mul_pos two_pos S.m_pos) hc

/-- The one-dimensional harmonic oscillator that describes the motion along one axis. -/
def axisOscillator (i : ι) : HarmonicOscillator where
  m := S.m
  k := S.k i
  m_pos := S.m_pos
  k_pos := S.k_pos i

/-- The square root of the mass times the angular frequency of an axis is not zero. -/
lemma sqrt_m_mul_axisOscillator_ω_ne_zero (i : ι) : √(S.m * (S.axisOscillator i).ω) ≠ 0 :=
  (Real.sqrt_pos.2 (mul_pos S.m_pos (S.axisOscillator i).ω_pos)).ne'

/-!

## B. The energy of an axis

-/

/-- The energy of the motion along the axis `i`, the sum of its kinetic and potential energies. -/
noncomputable def axisEnergy (i : ι) (p q : EuclideanSpace ℝ ι) : ℝ :=
  p i ^ 2 / (2 * S.m) + S.k i * q i ^ 2 / 2

lemma axisEnergy_eq (i : ι) (p q : EuclideanSpace ℝ ι) :
    S.axisEnergy i p q = p i ^ 2 / (2 * S.m) + S.k i * q i ^ 2 / 2 := rfl

/-- The energy of an axis is the Hamiltonian of its one-dimensional oscillator, at the momentum
and the displacement along that axis. -/
lemma axisEnergy_eq_axisOscillator_hamiltonian (i : ι) (t : Time) (p q : EuclideanSpace ℝ ι) :
    S.axisEnergy i p q = (S.axisOscillator i).hamiltonian t
      (EuclideanSpace.single 0 (p i)) (EuclideanSpace.single 0 (q i)) := by
  simp [axisEnergy_eq, HarmonicOscillator.hamiltonian_eq, axisOscillator]
  ring

/-- The energy of an axis in terms of the angular frequency of its oscillator. -/
lemma axisEnergy_eq_axisOscillator_ω (i : ι) (p q : EuclideanSpace ℝ ι) :
    S.axisEnergy i p q =
      (p i ^ 2 + S.m ^ 2 * (S.axisOscillator i).ω ^ 2 * q i ^ 2) / (2 * S.m) := by
  have := S.m_ne_zero
  rw [axisEnergy_eq, HarmonicOscillator.ω_sq, axisOscillator]
  field_simp

/-- The energy of an axis is never negative. -/
lemma axisEnergy_nonneg (i : ι) (p q : EuclideanSpace ℝ ι) : 0 ≤ S.axisEnergy i p q := by
  have := S.m_pos
  have := S.k_pos i
  rw [axisEnergy_eq]
  positivity

/-- The energy of an axis vanishes exactly when the particle is at rest at the equilibrium of that
axis. -/
lemma axisEnergy_eq_zero_iff (i : ι) (p q : EuclideanSpace ℝ ι) :
    S.axisEnergy i p q = 0 ↔ p i = 0 ∧ q i = 0 := by
  have hm := S.m_pos
  have hk := S.k_pos i
  rw [axisEnergy_eq, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp

/-- The energy of an axis is a smooth function on phase space. -/
@[fun_prop]
lemma contDiff_axisEnergy [Fintype ι] (i : ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (S.axisEnergy i)) := by
  simp only [Function.uncurry_def, axisEnergy_eq]
  fun_prop

/-!

## C. The Hamiltonian

The oscillator is a particle in the potential `∑ i, k i * q i ^ 2 / 2` of its springs. Its
Hamiltonian is the Hamiltonian of Physlib's `ParticleInPotential`, the kinetic energy
`1 / (2 * m) * ⟪p, p⟫_ℝ` of the particle plus this potential energy.

-/

variable [Fintype ι]

/-- The anisotropic harmonic oscillator as a particle in the potential energy of its springs. -/
noncomputable def toParticleInPotential : ParticleInPotential (EuclideanSpace ℝ ι) where
  m := S.m
  m_pos := S.m_pos
  V q := ∑ i, S.k i * q i ^ 2 / 2
  contDiff_V := by fun_prop

@[simp]
lemma toParticleInPotential_m : S.toParticleInPotential.m = S.m := rfl

/-- The Hamiltonian of the anisotropic harmonic oscillator, the Hamiltonian of the particle in the
potential energy of its springs. -/
noncomputable abbrev hamiltonian (p q : EuclideanSpace ℝ ι) : ℝ :=
  S.toParticleInPotential.hamiltonian p q

/-- The Hamiltonian is the kinetic energy of the particle plus the potential energy of the
springs. -/
lemma hamiltonian_eq (p q : EuclideanSpace ℝ ι) :
    S.hamiltonian p q = 1 / (2 * S.m) * ⟪p, p⟫_ℝ + ∑ i, S.k i * q i ^ 2 / 2 := rfl

/-- The Hamiltonian is the sum of the energies of the axes. -/
lemma hamiltonian_eq_sum_axisEnergy (p q : EuclideanSpace ℝ ι) :
    S.hamiltonian p q = ∑ i, S.axisEnergy i p q := by
  simp only [hamiltonian_eq, axisEnergy_eq, Finset.sum_add_distrib,
    real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Hamiltonian is a smooth function on phase space. -/
@[fun_prop]
lemma contDiff_hamiltonian {n : WithTop ℕ∞} : ContDiff ℝ n (Function.uncurry S.hamiltonian) := by
  simp only [Function.uncurry_def, hamiltonian_eq]
  fun_prop

/-!

## D. Gradients

-/

/-- The gradient of the Hamiltonian in the momentum is the velocity of the particle. -/
lemma hasGradientAt_hamiltonian_momentum (p q : EuclideanSpace ℝ ι) :
    HasGradientAt (S.hamiltonian · q) (S.m⁻¹ • p) p := by
  have h : DifferentiableAt ℝ (S.hamiltonian · q) p := by
    simp only [hamiltonian_eq]
    fun_prop
  simpa [ParticleInPotential.gradient_hamiltonian_momentum] using h.hasGradientAt

section

variable [DecidableEq ι]

/-- The gradient of the energy of an axis in the momentum is the velocity along that axis. -/
lemma hasGradientAt_axisEnergy_momentum (i : ι) (p q : EuclideanSpace ℝ ι) :
    HasGradientAt (fun p' => S.axisEnergy i p' q) ((p i / S.m) • EuclideanSpace.single i 1) p := by
  have hd : HasDerivAt (fun x => x ^ 2 / (2 * S.m) + S.k i * q i ^ 2 / 2) (p i / S.m) (p i) :=
    (((hasDerivAt_pow 2 (p i)).div_const (2 * S.m)).add_const _).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp)
  exact HasDerivAt.comp_hasGradientAt (f := fun p' : EuclideanSpace ℝ ι => p' i)
    (hasGradientAt_coord i p) hd

/-- The gradient of the energy of an axis in the position is minus the force of its spring. -/
lemma hasGradientAt_axisEnergy_position (i : ι) (p q : EuclideanSpace ℝ ι) :
    HasGradientAt (fun q' => S.axisEnergy i p q') ((S.k i * q i) • EuclideanSpace.single i 1)
      q := by
  have hd : HasDerivAt (fun x => p i ^ 2 / (2 * S.m) + S.k i * x ^ 2 / 2) (S.k i * q i) (q i) :=
    ((((hasDerivAt_pow 2 (q i)).const_mul (S.k i)).div_const 2).const_add _).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring)
  exact HasDerivAt.comp_hasGradientAt (f := fun q' : EuclideanSpace ℝ ι => q' i)
    (hasGradientAt_coord i q) hd

/-- The gradient of the Hamiltonian in the position is minus the total force of the springs. -/
lemma hasGradientAt_hamiltonian_position (p q : EuclideanSpace ℝ ι) :
    HasGradientAt (fun q' => S.hamiltonian p q')
      (∑ i, (S.k i * q i) • EuclideanSpace.single i 1) q := by
  simp only [hamiltonian_eq_sum_axisEnergy, hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i _ =>
    (S.hasGradientAt_axisEnergy_position i p q).hasFDerivAt

end

/-!

## E. Poisson brackets

-/

/-- The energies of any two axes Poisson-commute. -/
lemma poissonBracket_axisEnergy_axisEnergy (i j : ι) (p q : EuclideanSpace ℝ ι) :
    poissonBracket (S.axisEnergy i) (S.axisEnergy j) p q = 0 := by
  classical
  rw [poissonBracket_eq_of_hasGradientAt (S.hasGradientAt_axisEnergy_momentum i p q)
    (S.hasGradientAt_axisEnergy_position i p q) (S.hasGradientAt_axisEnergy_momentum j p q)
    (S.hasGradientAt_axisEnergy_position j p q)]
  obtain rfl | hij := eq_or_ne i j
  · simp [inner_smul_left, inner_smul_right]
    ring
  · simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, hij]

/-- The energy of each axis Poisson-commutes with the Hamiltonian. -/
lemma poissonBracket_axisEnergy_hamiltonian (i : ι) (p q : EuclideanSpace ℝ ι) :
    poissonBracket (S.axisEnergy i) S.hamiltonian p q = 0 := by
  classical
  rw [poissonBracket_eq_of_hasGradientAt (S.hasGradientAt_axisEnergy_momentum i p q)
    (S.hasGradientAt_axisEnergy_position i p q) (S.hasGradientAt_hamiltonian_momentum p q)
    (S.hasGradientAt_hamiltonian_position p q)]
  simp [inner_smul_left, inner_smul_right, inner_sum, EuclideanSpace.inner_single_left]
  ring

end AnisotropicHarmonicOscillator

end ClassicalMechanics
