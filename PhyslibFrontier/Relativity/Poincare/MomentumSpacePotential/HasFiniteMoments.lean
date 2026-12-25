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
integrable. Here `‖k‖` is the Euclidean norm of the momentum. Then the derivatives of its
plane-wave integral can be taken again and again. The first derivative multiplies the
momentum-space potential by `-I/ℏ` times the covariant momentum, and this product is again
integrable with an integrable first moment. Here `I` is the imaginary unit and `ℏ` the reduced
Planck constant.

## ii. Key results

- `momentumSpacePotential.HasFiniteMoments` : the condition that the momentum-space potential has
  finite moments.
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

/-!

## B. Integrability of the derivatives

-/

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

end Lorentz.ISL2C.momentumSpacePotential
