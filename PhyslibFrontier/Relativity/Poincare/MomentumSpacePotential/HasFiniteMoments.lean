/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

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

## iii. Table of contents

- A. Finite moments
- B. Integrability of the derivatives

## iv. References

* Wikipedia, Fourier transform, section Differentiation. A Fourier transform can be
  differentiated under the integral when the function times the variable is integrable.
  <https://en.wikipedia.org/wiki/Fourier_transform#Differentiation>.
  [ref: wikipedia_fourier_transform]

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

end Lorentz.ISL2C.momentumSpacePotential
