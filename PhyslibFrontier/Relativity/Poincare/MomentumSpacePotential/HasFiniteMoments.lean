/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationHelicity
public import PhyslibFrontier.Relativity.Poincare.MomentumSpacePotential.Basic
public import PhyslibFrontier.Relativity.Poincare.PlaneWaveIntegral
/-!

# Finite moments of the momentum-space potential

## i. Overview

A photon of definite helicity has a complex wave function `ψ` on the orbit of the reference
momentum `masslessMomentum c E 2`. Here `c` is the speed of light and `E` the energy of the
photon. Its momentum-space potential `Lorentz.ISL2C.momentumSpacePotential L s ψ` is the wave
function times the complex polarization at each momentum `k`. Here `L k` is the standard Lorentz
transformation to `k`, and `s = ± 1` the helicity sign.

The momentum-space potential has finite moments for a measure `ρ` on the orbit if, for every
natural number `n` and every index `μ`, the product of `‖k‖ ^ n` and its component `μ` is
integrable. Here `‖k‖` is the Euclidean norm of the momentum. Changing the wave function on a set
of measure zero does not change this property. So it is a property of a one-particle state, not
only of a chosen wave function. The wave functions with this property form a complex vector
space. Translations keep it, since they only multiply the wave function by phases.

At each momentum, a Lorentz transformation induces an element of the little group of the
reference momentum, the Wigner element (`Lorentz.ISL2C.wignerElement`). It is the analogue of the
Wigner rotation of a massive particle. An axial rotation is a lifted rotation about the z axis.
Suppose the measure is Lorentz invariant. Then a Lorentz transformation keeps finite moments if
its Wigner element is an axial rotation at almost every momentum. The momentum-space potential
then transforms as a four-vector, with no gauge mode. A Lorentz transformation changes `‖k‖` by
at most a fixed factor. Take the light-front boosts as standard Lorentz transformations. The
Wigner element is then an axial rotation for every `SL(2, ℂ)` matrix whose lower-left entry
vanishes. The lifts of rotations about the z axis and of boosts along it are such matrices. So
they keep the finite moments of every one-particle state of a photon.

With finite moments, each component of the momentum-space potential times a component of the
momentum is integrable, with an integrable first moment. These products make up the field
strength in momentum space. The
plane-wave integral of the momentum-space potential can also be differentiated again and again.
The first derivative multiplies the momentum-space potential by `-I/ℏ` times the covariant
momentum, and this product is again integrable with an integrable first moment. Here `I` is the
imaginary unit and `ℏ` the reduced Planck constant.

## ii. Key results

- `momentumSpacePotential.HasFiniteMoments` : the condition that the momentum-space potential has
  finite moments.
- `momentumSpacePotential.HasFiniteMoments.congr` : the condition only depends on the wave
  function up to a set of measure zero.
- `momentumSpacePotential.HasFiniteMoments.add` : the condition holds for sums of wave functions.
- `momentumSpacePotential.HasFiniteMoments.const_smul` : the condition holds for complex
  multiples of a wave function.
- `momentumSpacePotential.HasFiniteMoments.inducedRepresentation_ofTranslation` : the condition
  is kept by translations.
- `momentumSpacePotential.HasFiniteMoments.sub` : the condition holds for differences of wave
  functions.
- `momentumSpacePotential.HasFiniteMoments.integrable_mul` : with finite moments, each component
  times a component of the momentum is integrable.
- `momentumSpacePotential.HasFiniteMoments.integrable_norm_mul_norm_mul` : that product has an
  integrable first moment.
- `momentumSpacePotential.HasFiniteMoments.integrable_norm_mul_norm_neg_I_div_mul_sub` : so has
  the momentum-space field strength times `-I/ℏ`.
- `momentumSpacePotential.HasFiniteMoments.integrable_neg_I_div_mul_mul` : with finite moments,
  its product with `-I/ℏ` times the covariant momentum is integrable.
- `momentumSpacePotential.HasFiniteMoments.integrable_norm_mul_norm_neg_I_div_mul_mul` : with
  finite moments, that product has an integrable first moment.
- `momentumSpacePotential.HasFiniteMoments.inducedRepresentation_ofSL2C` : the condition is kept
  by a Lorentz transformation whose Wigner element is an axial rotation.
- `momentumSpacePotential.HasFiniteMoments.inducedUnitaryRepresentationHelicity` : the condition is
  kept for photon states by Poincaré transformations with upper triangular `SL(2, ℂ)` matrix.

## iii. Table of contents

- A. Finite moments
- B. Integrability of the derivatives
- C. Lorentz transformations

## iv. References

* Wikipedia, Fourier transform, section Differentiation. A Fourier transform can be
  differentiated under the integral when the function times the variable is integrable.
  <https://en.wikipedia.org/wiki/Fourier_transform#Differentiation>.
  [ref: wikipedia_fourier_transform]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 5.3, after
  equation (123), the light-front boosts form a group and their Wigner rotations are the identity.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E123>. [ref: polyzou2012_spin]

-/

@[expose] public section

namespace Lorentz.ISL2C.momentumSpacePotential

open Lorentz.Vector LorentzGroup MatrixGroups Lorentz.SL2C MeasureTheory
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Finite moments

-/

/-- The momentum-space potential of the photon wave function `ψ` has finite moments for the
measure `ρ` on the orbit. For every natural number `n` and every index `μ`, the product of
`‖k‖ ^ n` and the component `μ` is integrable. Here `k` is the four-momentum on the orbit and
`‖k‖` its Euclidean norm. Under this condition the plane-wave integral can be differentiated again
and again. -/
def HasFiniteMoments
    (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)
    (ρ : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))))
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) : Prop :=
  ∀ (n : ℕ) (μ : Fin 1 ⊕ Fin 3), Integrable (fun k : MulAction.orbit (restricted 3)
    (masslessMomentum c E (2 : Fin 3)) =>
      ‖(k : Lorentz.Vector 3)‖ ^ n • momentumSpacePotential L s ψ k μ) ρ

variable {L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))} {s : ℤˣ}
  {ρ : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))}
  {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}

/-- If the momentum-space potential has finite moments, each of its components is integrable. -/
lemma HasFiniteMoments.integrable (hψ : HasFiniteMoments L s ρ ψ) (μ : Fin 1 ⊕ Fin 3) :
    Integrable (fun k => momentumSpacePotential L s ψ k μ) ρ := by
  simpa using hψ 0 μ

/-- If the momentum-space potential has finite moments, then for every natural number `n` the
modulus of each component times `‖k‖ ^ n` is integrable. Here `‖k‖` is the Euclidean norm of the
four-momentum `k` on the orbit. -/
lemma HasFiniteMoments.integrable_pow_mul_norm (hψ : HasFiniteMoments L s ρ ψ) (n : ℕ)
    (μ : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      ‖(k : Lorentz.Vector 3)‖ ^ n * ‖momentumSpacePotential L s ψ k μ‖) ρ := by
  simpa [norm_smul] using (hψ n μ).norm

/-- Let the photon wave functions `ψ` and `φ` agree almost everywhere for the measure `ρ` on the
orbit. If the momentum-space potential of `ψ` has finite moments, so does that of `φ`. -/
lemma HasFiniteMoments.congr {φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))
    → ℂ} (hψ : HasFiniteMoments L s ρ ψ) (h : ψ =ᵐ[ρ] φ) : HasFiniteMoments L s ρ φ :=
  fun n μ => (hψ n μ).congr (h.mono fun k hk => by simp only [momentumSpacePotential_def, hk])

/-- If the momentum-space potentials of the photon wave functions `ψ` and `φ` have finite
moments, so does that of their sum. -/
lemma HasFiniteMoments.add {φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) →
    ℂ} (hψ : HasFiniteMoments L s ρ ψ) (hφ : HasFiniteMoments L s ρ φ) :
    HasFiniteMoments L s ρ (ψ + φ) := fun n μ => by
  refine ((hψ n μ).add (hφ n μ)).congr (ae_of_all _ fun k => ?_)
  simp only [Pi.add_apply, momentumSpacePotential_add, Complex.real_smul]
  ring

/-- If the momentum-space potential of the photon wave function `ψ` has finite moments, so does
that of its multiple by the complex number `a`. -/
lemma HasFiniteMoments.const_smul (hψ : HasFiniteMoments L s ρ ψ) (a : ℂ) :
    HasFiniteMoments L s ρ (a • ψ) := fun n μ => by
  refine ((hψ n μ).const_mul a).congr (ae_of_all _ fun k => ?_)
  simp only [momentumSpacePotential_smul, Complex.real_smul]
  ring

/-- If the momentum-space potentials of the photon wave functions `ψ` and `φ` have finite
moments, so does that of their difference. -/
lemma HasFiniteMoments.sub {φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) →
    ℂ} (hψ : HasFiniteMoments L s ρ ψ) (hφ : HasFiniteMoments L s ρ φ) :
    HasFiniteMoments L s ρ (ψ - φ) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ]
  exact hψ.add (hφ.const_smul (-1))

/-- Translating the photon wave function `ψ` by the spacetime displacement `a`, through the induced
representation with any representation `D` of the little group, keeps finite moments. Here `ℏ` is
the reduced Planck constant. -/
lemma HasFiniteMoments.inducedRepresentation_ofTranslation (hψ : HasFiniteMoments L s ρ ψ)
    (ℏ : ℝ) (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ) (a : SpaceTime 3) :
    HasFiniteMoments L s ρ (inducedRepresentation ℏ L D (ofTranslation a) ψ) := fun n μ => by
  refine ((hψ n μ).bdd_mul (c := 1)
    (f := fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      (translationPhase ℏ (ofTranslation a) (k : Lorentz.Vector 3) : ℂ))
    ((continuous_subtypeVal.comp ((continuous_translationPhase ℏ _).comp
      continuous_subtypeVal)).aestronglyMeasurable)
    (ae_of_all _ fun k => (Circle.norm_coe _).le)).congr (ae_of_all _ fun k => ?_)
  simp only [momentumSpacePotential_def, inducedRepresentation_ofTranslation_apply,
    translationPhase_ofTranslation, smul_eq_mul, Complex.real_smul]
  ring

/-!

## B. Integrability of the derivatives

-/

/-- If the momentum-space potential has finite moments for the measure `ρ` on the orbit, its
component `ν` times the component `μ` of the four-momentum `k` is integrable. Here `μ` and `ν` are
spacetime indices. These products make up the field strength in momentum space. -/
lemma HasFiniteMoments.integrable_mul (hψ : HasFiniteMoments L s ρ ψ) (μ ν : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      ((k : Lorentz.Vector 3) μ : ℂ) * momentumSpacePotential L s ψ k ν) ρ := by
  refine (hψ.integrable_pow_mul_norm 1 ν).mono'
    ((Complex.continuous_ofReal.comp ((Lorentz.Vector.coordCLM μ).continuous.comp
      continuous_subtypeVal)).aestronglyMeasurable.mul (hψ.integrable ν).aestronglyMeasurable)
    (ae_of_all _ fun k => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
  exact mul_le_mul_of_nonneg_right (Lorentz.Vector.abs_component_le_norm _ μ) (norm_nonneg _)

/-- If the momentum-space potential has finite moments for the measure `ρ` on the orbit, its
component `ν` times the component `μ` of the four-momentum `k` has an integrable first moment.
Here `μ` and `ν` are spacetime indices, and `‖k‖` is the Euclidean norm of `k`. -/
lemma HasFiniteMoments.integrable_norm_mul_norm_mul (hψ : HasFiniteMoments L s ρ ψ)
    (μ ν : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      ‖(k : Lorentz.Vector 3)‖ * ‖((k : Lorentz.Vector 3) μ : ℂ) *
        momentumSpacePotential L s ψ k ν‖) ρ := by
  refine (hψ.integrable_pow_mul_norm 2 ν).mono' ((aestronglyMeasurable_norm_orbit ρ).mul
    (hψ.integrable_mul μ ν).aestronglyMeasurable.norm) (ae_of_all _ fun k => ?_)
  rw [norm_mul, norm_norm, norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Lorentz.Vector.abs_component_le_norm _ μ) (norm_nonneg _)) (norm_nonneg _)

/-- If the momentum-space potential has finite moments for the measure `ρ` on the orbit, its
component `ν` times `-I/ℏ` times the covariant momentum `minkowskiMatrix μ μ * k μ` is integrable.
Here `μ` and `ν` are spacetime indices, and `k` is the four-momentum on the orbit. `I` is the
imaginary unit and `ℏ` the reduced Planck constant. -/
lemma HasFiniteMoments.integrable_neg_I_div_mul_mul (hψ : HasFiniteMoments L s ρ ψ) (ℏ : ℝ)
    (μ ν : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
        momentumSpacePotential L s ψ k ν) ρ :=
  ISL2C.integrable_neg_I_div_mul_mul ℏ ρ μ (hψ.integrable ν)
    ((hψ.integrable ν).mul_norm_of_integrable_sq_mul_norm (aestronglyMeasurable_norm_orbit ρ)
      (hψ.integrable_pow_mul_norm 2 ν))

/-- If the momentum-space potential has finite moments for the measure `ρ` on the orbit, its
component `ν` times `-I/ℏ` times the covariant momentum `minkowskiMatrix μ μ * k μ` has an
integrable first moment. Here `μ` and `ν` are spacetime indices, `k` is the four-momentum on the
orbit and `‖k‖` its Euclidean norm. `I` is the imaginary unit and `ℏ` the reduced Planck
constant. -/
lemma HasFiniteMoments.integrable_norm_mul_norm_neg_I_div_mul_mul
    (hψ : HasFiniteMoments L s ρ ψ) (ℏ : ℝ) (μ ν : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      ‖(k : Lorentz.Vector 3)‖ * ‖-(Complex.I / ℏ) *
        (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
          momentumSpacePotential L s ψ k ν‖) ρ :=
  ISL2C.integrable_norm_mul_norm_neg_I_div_mul_mul ℏ ρ μ (hψ.integrable ν)
    (hψ.integrable_pow_mul_norm 2 ν)

/-- If the momentum-space potential has finite moments for the measure `ρ` on the orbit, the
momentum-space field strength times `-I/ℏ` has an integrable first moment. For the spacetime
indices `μ` and `ν`, the momentum-space field strength is `k μ` times the component `ν` minus
`k ν` times the component `μ`. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean
norm. `I` is the imaginary unit and `ℏ` the reduced Planck constant. -/
lemma HasFiniteMoments.integrable_norm_mul_norm_neg_I_div_mul_sub
    (hψ : HasFiniteMoments L s ρ ψ) (ℏ : ℝ) (μ ν : Fin 1 ⊕ Fin 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      ‖(k : Lorentz.Vector 3)‖ * ‖-(Complex.I / ℏ) *
        ((k : Lorentz.Vector 3) μ * momentumSpacePotential L s ψ k ν -
          (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ)‖) ρ := by
  have hi := ((hψ.integrable_mul μ ν).sub (hψ.integrable_mul ν μ)).const_mul (-(Complex.I / ℏ))
  refine (((hψ.integrable_norm_mul_norm_mul μ ν).add
    (hψ.integrable_norm_mul_norm_mul ν μ)).const_mul ‖-(Complex.I / ℏ)‖).mono'
    ((aestronglyMeasurable_norm_orbit ρ).mul hi.aestronglyMeasurable.norm)
    (ae_of_all _ fun k => ?_)
  rw [norm_mul, norm_norm, norm_norm, norm_mul]
  calc _ ≤ ‖(k : Lorentz.Vector 3)‖ * (‖-(Complex.I / ℏ)‖ *
        (‖((k : Lorentz.Vector 3) μ : ℂ) * momentumSpacePotential L s ψ k ν‖ +
          ‖((k : Lorentz.Vector 3) ν : ℂ) * momentumSpacePotential L s ψ k μ‖)) := by
        gcongr
        exact norm_sub_le _ _
    _ = _ := by
        rw [Pi.add_apply]
        ring

/-!

## C. Lorentz transformations

-/

/-- A Lorentz transformation whose Wigner element is an axial rotation keeps finite moments. The
Lorentz transformation is given by the `SL(2, ℂ)` matrix `A`. It acts on the photon wave function
`ψ` through the induced representation of the helicity representation with label `-2 s`. Here
`s = ± 1` is the helicity sign and `ℏ` the reduced Planck constant. At almost every momentum `k`,
the Wigner element at `toRestrictedLorentzGroup A⁻¹ • k` must be an axial rotation. The measure `ρ`
on the orbit must be Lorentz invariant. -/
lemma HasFiniteMoments.inducedRepresentation_ofSL2C
    [SMulInvariantMeasure (restricted 3)
      (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) ρ]
    (hψ : HasFiniteMoments L s ρ ψ) (hE : E ≠ 0) (ℏ : ℝ) (A : SL(2, ℂ))
    (hA : ∀ᵐ k ∂ρ, ∃ w : Circle, wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k :
      MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) =
        (axialRotation c hE w).1) :
    HasFiniteMoments L s ρ (inducedRepresentation ℏ L
      (helicityRepresentation c hE (-2 * (s : ℤ))) (ofSL2C A) ψ) := fun n μ => by
  have hF (ν : Fin 1 ⊕ Fin 3) : Integrable (fun p : MulAction.orbit (restricted 3)
      (masslessMomentum c E (2 : Fin 3)) => ‖actionCLM (toLorentzGroup A) (p : Vector 3)‖ ^ n •
        momentumSpacePotential L s ψ p ν) ρ := by
    refine ((hψ.integrable_pow_mul_norm n ν).const_mul (‖actionCLM (toLorentzGroup A)‖ ^ n)).mono'
      ((((actionCLM (toLorentzGroup A)).continuous.comp continuous_subtypeVal).norm.pow
        n).aestronglyMeasurable.smul (hψ.integrable ν).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_smul, norm_pow, norm_norm, ← mul_assoc, ← mul_pow]
    gcongr
    exact (actionCLM (toLorentzGroup A)).le_opNorm _
  refine (integrable_finsetSum' Finset.univ fun ν _ =>
    ((measurePreserving_smul (toRestrictedLorentzGroup A⁻¹) ρ).integrable_comp_of_integrable
      (hF ν)).const_mul ((toLorentzGroup A).1 μ ν : ℂ)).congr ?_
  filter_upwards [hA] with k ⟨w, hw⟩
  have hk : actionCLM (toLorentzGroup A) ((toRestrictedLorentzGroup A⁻¹ • k :
      MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) : Vector 3) = k := by
    rw [actionCLM_apply, toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul]
  rw [Finset.sum_apply, momentumSpacePotential_inducedRepresentation_ofSL2C_of_wignerElement_eq
    L s hE ℏ A ψ k w hw, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Function.comp_apply, hk, Complex.real_smul]
  ring

section MasslessOrbit

variable (hE : 0 < E)

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-- A Poincaré transformation `g` whose `SL(2, ℂ)` matrix `g.lorentz` is upper triangular keeps the
finite moments of a photon state `f`. Upper triangular means that its lower-left entry vanishes.
Rotations about the z axis and boosts along it are such transformations. The bottom-right entry of
`g.lorentz` is a positive real number `r` times a phase `w`. The
state has helicity sign `s`, and `ℏ` is the reduced Planck constant. The standard Lorentz
transformations are the light-front boosts. The measure on the orbit is the invariant measure
`d³p / (2 ‖p‖)`, with `p` the spatial momentum. -/
lemma HasFiniteMoments.inducedUnitaryRepresentationHelicity {f : Lp ℂ 2 μ₀}
    (hf : HasFiniteMoments (lightFrontBoost c hE) s μ₀ ⇑f) (ℏ : ℝ) {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (w : Circle)
    (h11 : g.lorentz.1 1 1 = r * w) :
    HasFiniteMoments (lightFrontBoost c hE) s μ₀
      ⇑(inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ)) g f) := by
  refine HasFiniteMoments.congr (ψ := inducedRepresentation ℏ (lightFrontBoost c hE)
    (helicityRepresentation c hE.ne' (-2 * (s : ℤ))) g ⇑f) ?_
    (coeFn_inducedUnitaryRepresentationHelicity ℏ c hE _ g f).symm
  rw [← ofTranslation_mul_ofSL2C g, map_mul, mul_apply_eq_comp]
  refine HasFiniteMoments.inducedRepresentation_ofTranslation
    (HasFiniteMoments.inducedRepresentation_ofSL2C hf hE.ne' ℏ g.lorentz ?_) ℏ _ _
  filter_upwards [(measurePreserving_smul (toRestrictedLorentzGroup g.lorentz⁻¹)
    μ₀).quasiMeasurePreserving.ae (ae_masslessOrbitMeasure_add_pos _ _ 2)] with k hk
  have hp : ((toRestrictedLorentzGroup g.lorentz⁻¹ • k : MulAction.orbit (restricted 3)
      (masslessMomentum c E (2 : Fin 3))) : Vector 3) ∈ massShell c 0 := by
    rw [massShell_zero_eq_orbit_masslessMomentum hE]
    exact (toRestrictedLorentzGroup g.lorentz⁻¹ • k).2
  exact ⟨w, wignerElement_lightFrontBoost_eq_axialRotation hE (by rwa [lorentz_ofSL2C]) hr w
    (by rwa [lorentz_ofSL2C]) hp hk⟩

end MasslessOrbit

end Lorentz.ISL2C.momentumSpacePotential
