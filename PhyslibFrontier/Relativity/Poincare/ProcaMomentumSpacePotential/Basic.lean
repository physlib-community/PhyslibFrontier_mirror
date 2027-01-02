/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.PlaneWaveIntegral
public import PhyslibFrontier.Relativity.Poincare.SpinOnePolarizationRepresentationEquiv
public import PhyslibFrontier.Relativity.Poincare.StandardBoost
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneFlip
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexMk
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# The momentum-space potential of a massive spin-one wave function

## i. Overview

A massive particle of spin one has a wave function `ψ` on the orbit of the rest momentum
`restMomentum c m`. Here `m` is the mass and `c` the speed of light. At each momentum `k` its value
`ψ k` is a complex polarization vector in `ℂ³`, here `EuclideanSpace ℂ (Fin 3)`. The standard
Lorentz transformation `L k` is an element of `SL(2, ℂ)`. Its Lorentz transformation
`Λ = toLorentzGroup (L k)` carries the rest momentum to `k`. The momentum-space potential carries
the polarization vector along with it. For each spacetime index `μ`, its component `μ` at `k` is
`∑ i, ψ k i * (Λ • basis (Sum.inr i)) μ`. At rest it is the four-vector with zero time component
and spatial part `ψ k`. It is the amplitude of the plane wave of momentum `k` in the field of a
massive vector particle, the Proca field.

The momentum-space potential is complex-linear in the wave function. It determines the
polarization vector at each momentum, since the Lorentz transformation `Λ` can be inverted. It
satisfies the Lorenz condition at each momentum, because at rest its time component vanishes.
It grows at most linearly with the momentum. Every entry of the matrix of `Λ` is at most its
time-time entry in absolute value. That entry is `k⁰ / (m c)`, since `Λ` carries the rest momentum
to `k`. So a wave function with finite moments gives a potential with finite moments.

A Poincaré transformation acts on the wave function through the induced representation of the
spin-one representation `Lorentz.Vector.spinOneRepresentation`. The momentum-space potential then
transforms as a four-vector, times the translation phase. Unlike for the photon, no gauge mode
appears. The Wigner element at each momentum is a spatial rotation. It turns the polarization
vector at rest, and the standard Lorentz transformation carries the turned vector along.

The plane-wave integral of each component is the corresponding component of the Proca field in
spacetime. It transforms as a four-vector field under Poincaré transformations. Each component
solves the Klein–Gordon equation with the mass `m`. The field satisfies the Lorenz condition in
spacetime, so its divergence vanishes. Together they give the Proca equation for a field of mass
`m`. The divergence of its field strength is minus the square of the mass times the speed of light
divided by the reduced Planck constant, times the field. When the wave function has finite
moments, the field is smooth. With the invariant measure `d³p / (2 p⁰)` on the positive-energy
mass shell, the field determines the wave function.

Parity reverses the momentum of a particle. Build the momentum-space potential with the standard
boosts `Lorentz.ISL2C.standardBoost`. Reversing both the momentum and the polarization vector of
the wave function then reflects the potential by parity, `LorentzGroup.parity`. So the Proca field
transforms under parity as a polar four-vector field, with the event reflected in space.

Time reversal also reverses the momentum. It replaces the polarization vector by the spin flip
`Lorentz.Vector.spinOneFlip`, minus its complex conjugate. This turns the potential into the complex
conjugate of the potential reflected by parity. So the new Proca field at the event `x` is the
complex conjugate of the old field reflected by parity, taken at the event
`-(LorentzGroup.parity • x)`, reflected in time. Its time component is kept and its spatial
components change sign, as for a vector potential.

In quantum field theory the same particle is described by a covariant wave function. At each
momentum `k` it gives a complex polarization, an element of
`ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace k`, and Poincaré transformations carry it along directly.
The class of the momentum-space potential at `k` (`Lorentz.Vector.PolarizationSpace.complexMk`) is
this covariant wave function, as given by `Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv`.
So the classes of the momentum-space potentials transform by
`Lorentz.ISL2C.polarizationRepresentation`. For a massive particle the class determines the
potential, since no nonzero polarization vector is a pure gauge mode.

The Minkowski product of the momentum-space potentials of two wave functions, with the first
conjugated, is minus the inner product of the wave functions at the same momentum. So minus the
Minkowski square of the potential is the squared norm of the spin state.

## ii. Key results

- `Lorentz.ISL2C.procaMomentumSpacePotential` : the momentum-space potential of a massive
  spin-one wave function.
- `Lorentz.ISL2C.sum_inv_mul_procaMomentumSpacePotential` : it determines the polarization vector.
- `Lorentz.ISL2C.abs_mul_norm_procaMomentumSpacePotential_le` : it grows at most linearly with
  the momentum.
- `Lorentz.ISL2C.integrable_pow_mul_norm_procaMomentumSpacePotential` : it has one moment fewer
  than the wave function.
- `Lorentz.ISL2C.sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero` : it satisfies the
  Lorenz condition.
- `Lorentz.ISL2C.procaMomentumSpacePotential_inducedRepresentation` : it transforms as a
  four-vector under Poincaré transformations.
- `Lorentz.ISL2C.planeWaveIntegral_procaMomentumSpacePotential_inducedRepresentation` : the
  Proca field transforms as a four-vector field.
- `Lorentz.ISL2C.dAlembertian_planeWaveIntegral_procaMomentumSpacePotential` : each component of
  the Proca field solves the Klein–Gordon equation.
- `Lorentz.ISL2C.sum_deriv_planeWaveIntegral_procaMomentumSpacePotential_eq_zero` : the Proca
  field satisfies the Lorenz condition in spacetime.
- `sum_deriv_smul_deriv_sub_smul_deriv_planeWaveIntegral_procaMomentumSpacePotential` : the
  Proca field solves the Proca equation.
- `Lorentz.ISL2C.contDiff_planeWaveIntegral_procaMomentumSpacePotential` : the Proca field of a
  wave function with finite moments is smooth.
- `Lorentz.ISL2C.planeWaveIntegral_procaMomentumSpacePotential_inj` : the Proca field determines
  the wave function.
- `Lorentz.ISL2C.procaMomentumSpacePotential_standardBoost_neg_momentumReversal` : reversing the
  momentum and the polarization vector reflects the potential by parity.
- `planeWaveIntegral_procaMomentumSpacePotential_standardBoost_neg_momentumReversal` : reversing
  the momentum and the polarization vector reflects the Proca field by parity, as a polar
  four-vector field.
- `Lorentz.ISL2C.procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal` :
  reversing the momentum and flipping the polarization vector conjugates the parity-reflected
  potential.
- `planeWaveIntegral_procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal` :
  reversing the momentum and flipping the polarization vector conjugates the Proca field,
  reflects it by parity and reverses it in time.
- `Lorentz.ISL2C.complexMk_procaMomentumSpacePotential` : the class of the momentum-space potential
  is the covariant polarization wave function.
- `Lorentz.ISL2C.complexMk_procaMomentumSpacePotential_inducedRepresentation` : the classes of the
  momentum-space potentials transform as covariant polarization wave functions.
- `sum_minkowskiMatrix_mul_star_procaMomentumSpacePotential_mul_procaMomentumSpacePotential` (in
  `Lorentz.ISL2C`) : the Minkowski product of two potentials is minus the inner product of the
  wave functions.

## iii. Table of contents

- A. The momentum-space potential
- B. The Lorenz condition
- C. Poincaré transformations
- D. The Proca field in spacetime
- E. Parity
- F. Time reversal
- G. The covariant polarization wave function

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations. A massive field satisfies the Klein–Gordon
  equation, and its little group is the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Proca action, section "Equation". The Proca equation splits into the Lorenz
  condition and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Proca_action#Equation>. [ref: wikipedia_proca_action]
* Wikipedia contributors, Parity (physics), section Quantum field theory, vector fields and their
  odd intrinsic parity under parity.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_field_theory>.
  [ref: wikipedia_parity_physics]
* Wikipedia, T-symmetry, section Effect of time reversal on some variables of classical physics,
  subsection Odd, the vector potential changes sign under time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Odd>. [ref: wikipedia_t_symmetry]

-/

@[expose] public section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MatrixGroups Lorentz.SL2C MeasureTheory
open scoped Lorentz.Vector ContDiff

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The momentum-space potential

-/

/-- The momentum-space potential of the massive spin-one wave function `ψ`. The wave function
lives on the orbit of the rest momentum `restMomentum c m`, of a particle of mass `m`. Here `c` is
the speed of light. Its value at each momentum is a complex polarization vector. Write `Λ` for
`toLorentzGroup (L k)`, the Lorentz transformation of the standard transformation `L k`. It
carries the rest momentum to the momentum `k`. For each spacetime index `μ`, the component `μ` of
the potential at `k` is `∑ i, ψ k i * (Λ • basis (Sum.inr i)) μ`. -/
noncomputable def procaMomentumSpacePotential
    (L : StandardLorentzTransformation (restMomentum c m : Vector 3))
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))
    (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  ∑ i, ψ k i * ((toLorentzGroup (L k) • basis (Sum.inr i)) μ : ℂ)

variable (L : StandardLorentzTransformation (restMomentum c m : Vector 3))

/-- The momentum-space potential of the massive spin-one wave function `ψ` is the polarization
vector at the momentum `k`, carried to `k` by the standard Lorentz transformation `L k`. -/
lemma procaMomentumSpacePotential_def
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential L ψ k μ =
      ∑ i, ψ k i * ((toLorentzGroup (L k) • basis (Sum.inr i)) μ : ℂ) := rfl

/-- The momentum-space potential of the sum of two massive spin-one wave functions `ψ` and `φ` is
the sum of their momentum-space potentials. -/
lemma procaMomentumSpacePotential_add
    (ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential L (ψ + φ) k μ =
      procaMomentumSpacePotential L ψ k μ + procaMomentumSpacePotential L φ k μ := by
  simp only [procaMomentumSpacePotential_def, Pi.add_apply, PiLp.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Multiplying the massive spin-one wave function `ψ` by the complex number `a` multiplies its
momentum-space potential by `a`. -/
lemma procaMomentumSpacePotential_smul (a : ℂ)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential L (a • ψ) k μ = a * procaMomentumSpacePotential L ψ k μ := by
  simp only [procaMomentumSpacePotential_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The momentum-space potential of the difference of two massive spin-one wave functions `ψ` and
`φ` is the difference of their momentum-space potentials. -/
lemma procaMomentumSpacePotential_sub
    (ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential L (ψ - φ) k μ =
      procaMomentumSpacePotential L ψ k μ - procaMomentumSpacePotential L φ k μ := by
  simp only [procaMomentumSpacePotential_def, Pi.sub_apply, PiLp.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- At the rest momentum, with the standard Lorentz transformation `L` equal to the identity
there, the momentum-space potential of the massive spin-one wave function `ψ` is the four-vector
with zero time component and with the polarization vector as spatial part. This is its time
component. -/
lemma procaMomentumSpacePotential_inl_of_apply_eq_one
    (hL : L (restMomentum c m : Vector 3) = 1)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3)) :
    procaMomentumSpacePotential L ψ ⟨restMomentum c m, MulAction.mem_orbit_self _⟩ (Sum.inl 0) =
      0 := by
  simp [procaMomentumSpacePotential_def, hL, basis_apply]

/-- At the rest momentum, with the standard Lorentz transformation `L` equal to the identity
there, the spatial component `i` of the momentum-space potential of the massive spin-one wave
function `ψ` is the component `i` of the polarization vector. -/
lemma procaMomentumSpacePotential_inr_of_apply_eq_one
    (hL : L (restMomentum c m : Vector 3) = 1)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    procaMomentumSpacePotential L ψ ⟨restMomentum c m, MulAction.mem_orbit_self _⟩ (Sum.inr i) =
      ψ ⟨restMomentum c m, MulAction.mem_orbit_self _⟩ i := by
  simp [procaMomentumSpacePotential_def, hL, basis_apply, apply_ite Complex.ofReal]

/-- The momentum-space potential of the massive spin-one wave function `ψ` determines the
polarization vector at each momentum `k`. Write `Λ` for `toLorentzGroup (L k)`, the Lorentz
transformation of the standard transformation `L k`. Applying the matrix of `Λ⁻¹` to the
potential at `k` gives the four-vector with zero time component and spatial part `ψ k`. This is
its spatial component `j`. -/
lemma sum_inv_mul_procaMomentumSpacePotential
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (j : Fin 3) :
    ∑ ν, (((toLorentzGroup (L k))⁻¹.1 (Sum.inr j) ν : ℝ) : ℂ) *
      procaMomentumSpacePotential L ψ k ν = ψ k j := by
  have h := congrArg (fun Λ : LorentzGroup 3 => Λ.1) (inv_mul_cancel (toLorentzGroup (L k)))
  simp only [lorentzGroupIsGroup_mul_coe, lorentzGroupIsGroup_one_coe] at h
  have hji (i : Fin 3) : ∑ ν, (toLorentzGroup (L k))⁻¹.1 (Sum.inr j) ν *
      (toLorentzGroup (L k)).1 ν (Sum.inr i) = if j = i then 1 else 0 := by
    rw [← Matrix.mul_apply, h, Matrix.one_apply]
    simp
  simp only [procaMomentumSpacePotential_def, lorentzGroup_smul_basis_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ i, ψ k i * ((∑ ν, (toLorentzGroup (L k))⁻¹.1 (Sum.inr j) ν *
        (toLorentzGroup (L k)).1 ν (Sum.inr i) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ => by push_cast; ring
    _ = ψ k j := by
        simp only [hji, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The momentum-space potential of the massive spin-one wave function `ψ` vanishes at the
momentum `k` if and only if the wave function vanishes there. -/
lemma forall_procaMomentumSpacePotential_eq_zero_iff
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    (∀ μ, procaMomentumSpacePotential L ψ k μ = 0) ↔ ψ k = 0 := by
  refine ⟨fun h => ?_, fun h μ => by simp [procaMomentumSpacePotential_def, h]⟩
  ext j
  rw [← sum_inv_mul_procaMomentumSpacePotential L ψ k j]
  simp [h]

/-- The momentum-space potential of the massive spin-one wave function `ψ` grows at most linearly
with the momentum. Here `m` is the mass, `c` the speed of light and `k` the four-momentum on the
orbit, with Euclidean norm `‖k‖`. The product of `|m * c.val|` and the norm of the component `μ` of
the potential is at most `3 * ‖k‖ * ‖ψ k‖`. -/
lemma abs_mul_norm_procaMomentumSpacePotential_le
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    |m * c.val| * ‖procaMomentumSpacePotential L ψ k μ‖ ≤ 3 * ‖(k : Vector 3)‖ * ‖ψ k‖ := by
  have hΛ (i : Fin 3) :
      |m * c.val| * |(toLorentzGroup (L k) • basis (Sum.inr i)) μ| ≤ ‖(k : Vector 3)‖ := by
    rw [lorentzGroup_smul_basis_apply]
    refine (abs_mul_abs_val_apply_le_abs_timeComponent_smul_restMomentum _ μ (Sum.inr i)).trans ?_
    rw [L.toLorentzGroup_smul_eq k.2, timeComponent_eq_apply_inl_zero]
    exact abs_component_le_norm _ _
  rw [procaMomentumSpacePotential_def]
  calc _ ≤ |m * c.val| * ∑ i, ‖ψ k i‖ * |(toLorentzGroup (L k) • basis (Sum.inr i)) μ| := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (abs_nonneg _)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = ∑ i, ‖ψ k i‖ * (|m * c.val| * |(toLorentzGroup (L k) • basis (Sum.inr i)) μ|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin 3, ‖ψ k‖ * ‖(k : Vector 3)‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul (PiLp.norm_apply_le _ _) (hΛ i)
          (by positivity) (norm_nonneg _)
    _ = 3 * ‖(k : Vector 3)‖ * ‖ψ k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Suppose the matrices of the standard Lorentz transformations `L` depend measurably on the
four-momentum. Then the component `μ` of the momentum-space potential of a measurable massive
spin-one wave function `ψ` depends measurably on the momentum. Here measurable means almost
everywhere strongly measurable for the measure `ρ` on the orbit. -/
lemma aestronglyMeasurable_procaMomentumSpacePotential (hL : Measurable fun p => (L p).1)
    {ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))}
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : AEStronglyMeasurable ψ ρ) (μ : Fin 1 ⊕ Fin 3) :
    AEStronglyMeasurable (fun k => procaMomentumSpacePotential L ψ k μ) ρ := by
  have hΛ := L.aestronglyMeasurable_toLorentzGroup hL ρ
  simp only [procaMomentumSpacePotential_def, lorentzGroup_smul_basis_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have hψi := (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).continuous
  have hΛi : Continuous fun Λ : LorentzGroup 3 => ((Λ.1 μ (Sum.inr i) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply _).comp
      ((continuous_apply μ).comp continuous_subtypeVal))
  exact (hψi.comp_aestronglyMeasurable hψ).mul (hΛi.comp_aestronglyMeasurable hΛ)

/-- The momentum-space potential of a massive spin-one wave function `ψ` has one moment fewer than
the wave function. The mass `m` is nonzero and the standard Lorentz transformations `L` are
measurable. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean norm. If
`‖k‖ ^ (n + 1) * ‖ψ k‖` is integrable for the measure `ρ` on the orbit, so is `‖k‖ ^ n` times the
norm of each component of the potential. -/
lemma integrable_pow_mul_norm_procaMomentumSpacePotential (hm : m ≠ 0)
    (hL : Measurable fun p => (L p).1)
    {ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))}
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : AEStronglyMeasurable ψ ρ) {n : ℕ}
    (hn : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ (n + 1) * ‖ψ k‖) ρ) (μ : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ n * ‖procaMomentumSpacePotential L ψ k μ‖) ρ := by
  have hmc : 0 < |m * c.val| := abs_pos.2 (mul_ne_zero hm c.val_ne_zero)
  refine (hn.const_mul (3 / |m * c.val|)).mono' (((aestronglyMeasurable_norm_orbit ρ).pow n).mul
    (aestronglyMeasurable_procaMomentumSpacePotential L hL hψ μ).norm) (ae_of_all _ fun k => ?_)
  rw [norm_mul, norm_pow, norm_norm, norm_norm, pow_succ]
  have h := abs_mul_norm_procaMomentumSpacePotential_le L ψ k μ
  calc _ = ‖(k : Vector 3)‖ ^ n * (|m * c.val| * ‖procaMomentumSpacePotential L ψ k μ‖) /
        |m * c.val| := by field_simp
    _ ≤ ‖(k : Vector 3)‖ ^ n * (3 * ‖(k : Vector 3)‖ * ‖ψ k‖) / |m * c.val| := by gcongr
    _ = _ := by ring

/-- Each component of the momentum-space potential of a massive spin-one wave function `ψ` is
integrable when `‖k‖ * ‖ψ k‖` is integrable for the measure `ρ` on the orbit. Here `k` is the
four-momentum on the orbit and `‖k‖` its Euclidean norm. The mass `m` is nonzero and the standard
Lorentz transformations `L` are measurable. -/
lemma integrable_procaMomentumSpacePotential (hm : m ≠ 0) (hL : Measurable fun p => (L p).1)
    {ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))}
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : AEStronglyMeasurable ψ ρ)
    (h₁ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖ψ k‖) ρ) (μ : Fin 1 ⊕ Fin 3) :
    Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ := by
  have h := integrable_pow_mul_norm_procaMomentumSpacePotential L hm hL hψ (n := 0)
    (by simpa using h₁) μ
  exact (integrable_norm_iff (aestronglyMeasurable_procaMomentumSpacePotential L hL hψ μ)).1
    (by simpa using h)

/-!

## B. The Lorenz condition

-/

/-- The momentum-space potential of the massive spin-one wave function `ψ` satisfies the Lorenz
condition at each momentum `k` of the orbit. Its contraction with the covariant momentum
`minkowskiMatrix μ μ * k μ`, summed over the spacetime index `μ`, vanishes. At rest the potential
has no time component, so it is orthogonal to the rest momentum. -/
lemma sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    ∑ μ, ((minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) : ℂ) *
      procaMomentumSpacePotential L ψ k μ = 0 := by
  have hε (i : Fin 3) : ∑ μ, minkowskiMatrix μ μ * (k : Vector 3) μ *
      (toLorentzGroup (L k) • basis (Sum.inr i)) μ = 0 := by
    rw [← minkowskiProduct_toCoord_minkowskiMatrix, L.minkowskiProduct_toLorentzGroup_smul k.2,
      minkowskiProduct_restMomentum_left, timeComponent_eq_apply_inl_zero, basis_apply]
    simp
  calc _ = ∑ i, ψ k i * ((∑ μ, minkowskiMatrix μ μ * (k : Vector 3) μ *
        (toLorentzGroup (L k) • basis (Sum.inr i)) μ : ℝ) : ℂ) := by
        simp only [procaMomentumSpacePotential_def, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        push_cast
        ring
    _ = 0 := by simp [hε]

/-!

## C. Poincaré transformations

-/

/-- A Poincaré transformation `g` of the massive spin-one wave function `ψ` transforms its
momentum-space potential as a four-vector, times the translation phase. The mass `m` is nonzero.
The transformation acts on the wave function through the induced representation of the spin-one
representation. Here `ℏ` is the reduced Planck constant. Write `Λ` for `toLorentzGroup g.lorentz`.
The new potential at the momentum `k` is the translation phase times `Λ` applied to the old
potential at the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`. -/
lemma procaMomentumSpacePotential_inducedRepresentation (hm : m ≠ 0) (ℏ : ℝ) (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential L (inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ)
        k μ =
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) *
        ∑ ν, ((toLorentzGroup g.lorentz).1 μ ν : ℂ) *
          procaMomentumSpacePotential L ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k) ν := by
  rw [procaMomentumSpacePotential_def]
  simp only [inducedRepresentation_apply, PiLp.smul_apply, smul_eq_mul,
    ofLp_spinOneRepresentation_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ← MulAction.orbit.coe_smul]
  set p := toRestrictedLorentzGroup g⁻¹.lorentz • k
  set R : Fin 3 → Fin 3 → ℂ := fun i j =>
    ((toLorentzGroup (wignerElement L g p)).1 (Sum.inr i) (Sum.inr j) : ℂ) with hR
  have hk : momentumAction.smul g (p : Vector 3) = k := by
    rw [MulAction.orbit.coe_smul, ← momentumAction_smul, momentumAction_smul_inv_smul]
  have key (j : Fin 3) : ∑ ν, ((toLorentzGroup g.lorentz).1 μ ν : ℂ) *
      ((toLorentzGroup (L p) • basis (Sum.inr j)) ν : ℂ) =
      ∑ i, R i j * ((toLorentzGroup (L k) • basis (Sum.inr i)) μ : ℂ) := by
    rw [sum_ofReal_mul_ofReal_eq_ofReal_smul_apply, toLorentzGroup_lorentz_smul_toLorentzGroup_smul,
      hk, ← coe_littleGroupToRotations hm ⟨wignerElement L g p,
        L.wignerElement_mem_comap_stabilizer g p.2⟩, rotation_smul_basis_inr, Finset.smul_sum]
    simp only [coe_littleGroupToRotations, smul_comm (toLorentzGroup (L k)) (_ : ℝ)
      (_ : Vector 3), apply_sum, apply_smul, Complex.ofReal_sum, Complex.ofReal_mul, hR]
  calc _ = (translationPhase ℏ g p : ℂ) * ∑ j, ψ p j *
        ∑ i, R i j * ((toLorentzGroup (L k) • basis (Sum.inr i)) μ : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = (translationPhase ℏ g p : ℂ) * ∑ j, ψ p j * ∑ ν, ((toLorentzGroup g.lorentz).1 μ ν : ℂ) *
        ((toLorentzGroup (L p) • basis (Sum.inr j)) ν : ℂ) := by simp only [key]
    _ = _ := by
        simp only [procaMomentumSpacePotential_def, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ν _ => by ring

/-!

## D. The Proca field in spacetime

-/

/-- The Proca field of a massive spin-one wave function transforms as a four-vector field. The
mass `m` is nonzero. The component `μ` of the field is the plane-wave integral of the component
`μ` of the momentum-space potential. Transform the wave function `ψ` by the Poincaré
transformation `g`, through the induced representation of the spin-one representation. Here `ℏ`
is the reduced Planck constant and `L` a measurable choice of standard Lorentz transformations.
The measure `ρ` on the orbit is Lorentz invariant, and each component of the momentum-space
potential is integrable. Write `Λ` for `toLorentzGroup g.lorentz`. The new field at the event `x`
is `Λ` applied to the old field at the event `g⁻¹ • x`, which `g` moves to `x`. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_inducedRepresentation (hm : m ≠ 0) (ℏ : ℝ)
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    [SMulInvariantMeasure (restricted 3)
      (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ρ]
    (hL : Measurable fun p => (L p).1) (g : ISL2C)
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ ν, Integrable (fun k => procaMomentumSpacePotential L ψ k ν) ρ) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ ρ (fun k => procaMomentumSpacePotential L
        (inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ) k μ) x =
      ∑ ν, ((toLorentzGroup g.lorentz).1 μ ν : ℂ) *
        planeWaveIntegral ℏ ρ (fun k => procaMomentumSpacePotential L ψ k ν) (g⁻¹ • x) := by
  have hf : (fun k => procaMomentumSpacePotential L
      (inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ) k μ) =
      ∑ ν, ((toLorentzGroup g.lorentz).1 μ ν : ℂ) • inducedRepresentation ℏ L
        (Representation.trivial ℂ _ ℂ) g (fun k => procaMomentumSpacePotential L ψ k ν) := by
    funext k
    rw [procaMomentumSpacePotential_inducedRepresentation L hm, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Pi.smul_apply, inducedRepresentation_trivial_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hi (ν : Fin 1 ⊕ Fin 3) : Integrable (((toLorentzGroup g.lorentz).1 μ ν : ℂ) •
      inducedRepresentation ℏ L (Representation.trivial ℂ _ ℂ) g
        (fun k => procaMomentumSpacePotential L ψ k ν)) ρ :=
    (memLp_one_iff_integrable.1 (memLp_inducedRepresentation ℏ L hL
      (Representation.trivial ℂ _ ℂ) continuous_snd (fun _ _ => rfl) g
      (memLp_one_iff_integrable.2 (hψ ν)))).smul _
  rw [hf, planeWaveIntegral_finsetSum ℏ ρ _ fun ν _ => hi ν, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [planeWaveIntegral_smul, Pi.smul_apply, planeWaveIntegral_inducedRepresentation_trivial,
    smul_eq_mul]

/-- Each component of the Proca field of a massive spin-one wave function `ψ` solves the
Klein–Gordon equation with the mass `m`. The d'Alembertian sends the component `μ` to
`-((m * c.val) ^ 2 / ℏ ^ 2)` times itself. Here `c` is the speed of light and `ℏ` the reduced Planck
constant. This needs the component `μ` of the momentum-space potential to be integrable for the
measure `ρ` on the orbit, and also its modulus times `‖k‖ ^ 2`, where `k` is the four-momentum on
the orbit. -/
lemma dAlembertian_planeWaveIntegral_procaMomentumSpacePotential (ℏ : ℝ)
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (μ : Fin 1 ⊕ Fin 3) (hψ : Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₂ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖) ρ) :
    SpaceTime.dAlembertian (planeWaveIntegral ℏ ρ fun k => procaMomentumSpacePotential L ψ k μ) =
      (-((m * c.val) ^ 2 / ℏ ^ 2)) •
        planeWaveIntegral ℏ ρ fun k => procaMomentumSpacePotential L ψ k μ := by
  rw [dAlembertian_planeWaveIntegral ℏ ρ hψ hψ₂, minkowskiProduct_restMomentum_self]

/-- The Proca field of a massive spin-one wave function `ψ` satisfies the Lorenz condition in
spacetime. The sum over the spacetime index `μ` of the derivative along the coordinate `μ` of the
component `μ` vanishes. Here `ℏ` is the reduced Planck constant. This needs every component of the
momentum-space potential to be integrable for the measure `ρ` on the orbit, and also its modulus
times `‖k‖`, where `k` is the four-momentum on the orbit. -/
lemma sum_deriv_planeWaveIntegral_procaMomentumSpacePotential_eq_zero (ℏ : ℝ)
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) :
    ∑ μ, SpaceTime.deriv μ (planeWaveIntegral ℏ ρ fun k => procaMomentumSpacePotential L ψ k μ) =
      0 := by
  rw [Finset.sum_congr rfl fun μ _ => deriv_planeWaveIntegral ℏ ρ μ (hψ μ) (hψ₁ μ),
    ← planeWaveIntegral_finsetSum ℏ ρ _ fun μ _ => integrable_neg_I_div_mul_mul ℏ ρ μ (hψ μ)
      (hψ₁ μ)]
  have h0 : (∑ μ, fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      -(Complex.I / ℏ) * ((minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) : ℂ) *
        procaMomentumSpacePotential L ψ k μ) = 0 := by
    funext k
    rw [Finset.sum_apply, Pi.zero_apply, ← mul_zero (-(Complex.I / ℏ)),
      ← sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero L ψ k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => mul_assoc _ _ _
  rw [h0]
  funext x
  simp [planeWaveIntegral_def]

/-- Each component of the Proca field of a massive spin-one wave function `ψ` is `N` times
continuously differentiable when `ψ` has finite moments up to order `N + 1`. That is,
`‖k‖ ^ (n + 1) * ‖ψ k‖` is integrable for the measure `ρ` on the orbit, for every natural number
`n ≤ N`. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean norm. The mass `m` is
nonzero, `ℏ` is the reduced Planck constant and the standard Lorentz transformations `L` are
measurable. -/
lemma contDiff_planeWaveIntegral_procaMomentumSpacePotential (hm : m ≠ 0) (ℏ : ℝ)
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    (hL : Measurable fun p => (L p).1) {N : ℕ∞}
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : AEStronglyMeasurable ψ ρ)
    (hn : ∀ n : ℕ, n ≤ N → Integrable
      (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ ^ (n + 1) * ‖ψ k‖) ρ) (μ : Fin 1 ⊕ Fin 3) :
    ContDiff ℝ N (planeWaveIntegral ℏ ρ fun k => procaMomentumSpacePotential L ψ k μ) :=
  contDiff_planeWaveIntegral ℏ ρ fun n hn' =>
    integrable_pow_mul_norm_procaMomentumSpacePotential L hm hL hψ (hn n hn') μ

/-- The Proca field of a massive spin-one wave function `ψ` solves the Proca equation with the
mass `m`. Its field strength has components `minkowskiMatrix μ μ` times the derivative along `μ` of
the component `ν`, minus `minkowskiMatrix ν ν` times the derivative along `ν` of the component `μ`.
Here `μ` and `ν` are spacetime indices. The divergence of the field strength is
`-((m * c.val) ^ 2 / ℏ ^ 2)` times the component `ν` of the field. Here `c` is the speed of light
and `ℏ` the reduced Planck constant. This needs every component of the momentum-space potential to
be integrable for the measure `ρ` on the orbit, and also its modulus times `‖k‖ ^ 2`, where `k` is
the four-momentum on the orbit. -/
lemma sum_deriv_smul_deriv_sub_smul_deriv_planeWaveIntegral_procaMomentumSpacePotential (ℏ : ℝ)
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) (ν : Fin 1 ⊕ Fin 3) :
    ∑ μ, SpaceTime.deriv μ (minkowskiMatrix μ μ • SpaceTime.deriv μ (planeWaveIntegral ℏ ρ
        fun k => procaMomentumSpacePotential L ψ k ν) - minkowskiMatrix ν ν •
        SpaceTime.deriv ν (planeWaveIntegral ℏ ρ fun k => procaMomentumSpacePotential L ψ k μ)) =
      (-((m * c.val) ^ 2 / ℏ ^ 2)) •
        planeWaveIntegral ℏ ρ fun k => procaMomentumSpacePotential L ψ k ν := by
  have hψ₁ (μ : Fin 1 ⊕ Fin 3) := (hψ μ).mul_norm_of_integrable_sq_mul_norm
    (aestronglyMeasurable_norm_orbit ρ) (hψ₂ μ)
  rw [SpaceTime.sum_deriv_smul_deriv_sub_smul_deriv
      fun μ => contDiff_two_planeWaveIntegral ℏ ρ (hψ μ) (hψ₂ μ),
    dAlembertian_planeWaveIntegral_procaMomentumSpacePotential L ℏ ρ ν (hψ ν) (hψ₂ ν),
    sum_deriv_planeWaveIntegral_procaMomentumSpacePotential_eq_zero L ℏ ρ hψ hψ₁]
  rw [show SpaceTime.deriv ν (0 : SpaceTime 3 → ℂ) = 0 from SpaceTime.deriv_const ν 0,
    _root_.smul_zero, sub_zero]

section MassiveOrbit

variable {ℏ : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The Proca field determines the massive spin-one wave function. The measure is the invariant
measure `d³p / (2 p⁰)` on the positive-energy mass shell of the mass `m`. Take two wave functions
`ψ` and `φ` whose momentum-space potentials have integrable components. Their Proca fields agree
if and only if the wave functions agree almost everywhere. This needs a nonzero reduced Planck
constant `ℏ`. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) μₘ)
    (hφ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L φ k μ) μₘ) :
    (∀ μ, planeWaveIntegral ℏ μₘ (fun k => procaMomentumSpacePotential L ψ k μ) =
      planeWaveIntegral ℏ μₘ (fun k => procaMomentumSpacePotential L φ k μ)) ↔ ψ =ᵐ[μₘ] φ := by
  refine ⟨fun h => ?_, fun h μ => planeWaveIntegral_congr_ae ℏ _
    (h.mono fun k hk => by simp only [procaMomentumSpacePotential_def, hk])⟩
  have h' : ∀ᵐ k ∂μₘ, ∀ μ, procaMomentumSpacePotential L ψ k μ =
      procaMomentumSpacePotential L φ k μ :=
    ae_all_iff.2 fun μ => (planeWaveIntegral_inj _ _ hℏ (hψ μ) (hφ μ)).1 (h μ)
  filter_upwards [h'] with k hk
  ext j
  rw [← sum_inv_mul_procaMomentumSpacePotential L ψ k j,
    ← sum_inv_mul_procaMomentumSpacePotential L φ k j]
  exact Finset.sum_congr rfl fun ν _ => by rw [hk ν]

end MassiveOrbit

/-!

## E. Parity

-/

section Parity

variable (hm : 0 < m)

/-- Reversing both the momentum and the polarization vector of a massive spin-one wave function
`ψ` reflects its momentum-space potential by parity, as a polar four-vector, when it is built with
the standard boosts. -/
lemma procaMomentumSpacePotential_standardBoost_neg_momentumReversal
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential (standardBoost c hm) (fun k => -ψ (momentumReversal _ k)) k μ =
      (minkowskiMatrix μ μ : ℂ) *
        procaMomentumSpacePotential (standardBoost c hm) ψ (momentumReversal _ k) μ := by
  have hk : (k : Vector 3) = (parity : LorentzGroup 3) • (momentumReversal _ k : Vector 3) := by
    rw [coe_momentumReversal_apply, parity_smul_parity_smul]
  rw [procaMomentumSpacePotential_def, procaMomentumSpacePotential_def, Finset.mul_sum, hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toLorentzGroup_standardBoost_parity_smul_smul_basis_inr, neg_apply, parity_smul_apply,
    PiLp.neg_apply]
  push_cast
  ring

/-- Reversing both the momentum and the polarization vector of a massive spin-one wave function
`ψ` reflects its Proca field by parity, as a polar four-vector field, when it is built with the
standard boosts and a measure `ρ` on the orbit that is kept by momentum reversal. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_standardBoost_neg_momentumReversal (ℏ : ℝ)
    {ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))}
    (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ ρ (fun k => procaMomentumSpacePotential (standardBoost c hm)
        (fun k => -ψ (momentumReversal _ k)) k μ) x =
      (minkowskiMatrix μ μ : ℂ) * planeWaveIntegral ℏ ρ
        (fun k => procaMomentumSpacePotential (standardBoost c hm) ψ k μ)
        ((parity : LorentzGroup 3) • x) := by
  simp only [procaMomentumSpacePotential_standardBoost_neg_momentumReversal hm]
  have h := congrFun (planeWaveIntegral_smul ℏ ρ (minkowskiMatrix μ μ : ℂ)
    fun k => procaMomentumSpacePotential (standardBoost c hm) ψ (momentumReversal _ k) μ) x
  rw [Pi.smul_apply, smul_eq_mul, planeWaveIntegral_momentumReversal ℏ ρ hρ
    fun k => procaMomentumSpacePotential (standardBoost c hm) ψ k μ] at h
  exact h

end Parity

/-!

## F. Time reversal

-/

section TimeReversal

variable (hm : 0 < m)

/-- Reversing the momentum of a massive spin-one wave function `ψ` and flipping its polarization
vector by `spinOneFlip` turns its momentum-space potential, built with the standard boosts, into
the complex conjugate of the potential reflected by parity. -/
lemma procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3) :
    procaMomentumSpacePotential (standardBoost c hm)
        (fun k => spinOneFlip (ψ (momentumReversal _ k))) k μ =
      (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ
        (procaMomentumSpacePotential (standardBoost c hm) ψ (momentumReversal _ k) μ) := by
  have hk : (k : Vector 3) = (parity : LorentzGroup 3) • (momentumReversal _ k : Vector 3) := by
    rw [coe_momentumReversal_apply, parity_smul_parity_smul]
  rw [procaMomentumSpacePotential_def, procaMomentumSpacePotential_def, map_sum, Finset.mul_sum,
    hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toLorentzGroup_standardBoost_parity_smul_smul_basis_inr, neg_apply, parity_smul_apply,
    ofLp_spinOneFlip_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
  push_cast
  ring

/-- Reversing the momentum of a massive spin-one wave function `ψ` and flipping its polarization
vector by `spinOneFlip` reverses its Proca field in time, as the complex conjugate of a polar
four-vector field, when it is built with the standard boosts and a measure `ρ` on the orbit that is
kept by momentum reversal. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal
    (ℏ : ℝ) {ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))}
    (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ ρ (fun k => procaMomentumSpacePotential (standardBoost c hm)
        (fun k => spinOneFlip (ψ (momentumReversal _ k))) k μ) x =
      (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (planeWaveIntegral ℏ ρ
        (fun k => procaMomentumSpacePotential (standardBoost c hm) ψ k μ)
        (-((parity : LorentzGroup 3) • x))) := by
  simp only [procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal hm]
  have h := congrFun (planeWaveIntegral_smul ℏ ρ (minkowskiMatrix μ μ : ℂ) fun k =>
    starRingEnd ℂ (procaMomentumSpacePotential (standardBoost c hm) ψ (momentumReversal _ k) μ)) x
  rw [Pi.smul_apply, smul_eq_mul, planeWaveIntegral_star_momentumReversal ℏ ρ hρ
    fun k => procaMomentumSpacePotential (standardBoost c hm) ψ k μ] at h
  exact h

end TimeReversal

/-!

## G. The covariant polarization wave function

-/

open Lorentz.Vector.PolarizationSpace (complexMk complexMk_congr complexMk_sum_mul_ofReal)

/-- Up to gauge transformations, the momentum-space potential of a massive spin-one wave function,
at each momentum, is its covariant polarization wave function there. -/
lemma complexMk_procaMomentumSpacePotential (ℏ : ℝ) (hm : m ≠ 0)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    complexMk (k : Vector 3) (procaMomentumSpacePotential L ψ k)
        (sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero L ψ k) =
      spinOnePolarizationRepresentationEquiv ℏ L hm ψ k := by
  have hε (i : Fin 3) := L.minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero k.2 i
  have h : ∑ μ, ((minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) : ℂ) *
      ∑ i, ψ k i * ((toLorentzGroup (L k) • basis (Sum.inr i)) μ : ℂ) = 0 := by
    rw [sum_minkowskiMatrix_mul_sum_mul_ofReal]
    simp [hε]
  rw [complexMk_congr _ h (funext (procaMomentumSpacePotential_def L ψ k)),
    complexMk_sum_mul_ofReal _ _ hε, spinOnePolarizationRepresentationEquiv_apply]

/-- Under a Poincaré transformation, the momentum-space potentials of a massive spin-one wave
function, taken up to gauge transformations, transform as a covariant polarization wave
function. -/
lemma complexMk_procaMomentumSpacePotential_inducedRepresentation (ℏ : ℝ) (hm : m ≠ 0)
    (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    complexMk (k : Vector 3)
        (procaMomentumSpacePotential L
          (inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ) k)
        (sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero L _ k) =
      polarizationRepresentation ℏ _ g (fun p => complexMk (p : Vector 3)
        (procaMomentumSpacePotential L ψ p)
        (sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero L ψ p)) k := by
  simp only [complexMk_procaMomentumSpacePotential L ℏ hm]
  exact congrFun (spinOnePolarizationRepresentationEquiv_inducedRepresentation ℏ L hm g ψ) k

/-- The Minkowski product of the momentum-space potentials of two massive spin-one wave functions,
with the first conjugated, is minus the inner product of the wave functions at the same
momentum. -/
lemma sum_minkowskiMatrix_mul_star_procaMomentumSpacePotential_mul_procaMomentumSpacePotential
    (hm : m ≠ 0)
    (ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) * star (procaMomentumSpacePotential L ψ k μ) *
        procaMomentumSpacePotential L φ k μ = -inner ℂ (ψ k) (φ k) := by
  rw [← Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm_complexMk
      (sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero L ψ k)
      (sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero L φ k),
    complexMk_procaMomentumSpacePotential L 0 hm, complexMk_procaMomentumSpacePotential L 0 hm,
    hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply]

end Lorentz.ISL2C
