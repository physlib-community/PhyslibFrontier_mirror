/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.HelicityProjection
/-!

# The spectrum of the helicity operator of a massive particle

## i. Overview

The helicity of a particle is its spin component along its direction of motion. For a particle of
spin `n / 2`, the helicity operator `Lorentz.ISL2C.helicityOperator μ n` measures it on the
square-integrable wave functions on a momentum orbit, for a measure `μ` on the orbit. The values
that a measurement of an observable can give form the spectrum of its operator. This file finds the
spectrum of the helicity operator of a massive particle.

Take the Lorentz-invariant measure on the orbit of a future timelike four-momentum. For it, zero
spatial momentum is a null set. So on every state the helicity operator solves the characteristic
equation of the spin component along the z axis. Its spectrum therefore lies among the helicities
`n / 2 - l`, for `l = 0, 1, …, n`. The projection `Lorentz.ISL2C.helicityProjection` onto each of
these helicities is nonzero. A nonzero projected state is a state of that helicity, so each
helicity lies in the spectrum. The spectrum is exactly the set of the `n + 1` helicities.

## ii. Key results

- `Lorentz.ISL2C.spectrum_helicityOperator_massiveOrbitMeasure` : on a massive orbit, the spectrum
  of the helicity operator is the set of the helicities `n / 2 - l`, for `l = 0, 1, …, n`.

## iii. Table of contents

- A. The spectrum of the helicity operator

## iv. References

* Wikipedia, Spectrum (functional analysis), section Point spectrum, the eigenvalues of an operator
  lie in its spectrum.
  <https://en.wikipedia.org/wiki/Spectrum_(functional_analysis)#Point_spectrum>.
  [ref: wikipedia_spectrum_functional_analysis]
* Wikipedia, Helicity (particle physics), section Overview, helicity as the projection of the spin
  onto the direction of the momentum.
  <https://en.wikipedia.org/wiki/Helicity_(particle_physics)#Overview>.
  [ref: wikipedia_helicity_particle_physics]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MeasureTheory
open scoped Lorentz.Vector

variable {q : Vector 3} (n : ℕ) (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

/-!

## A. The spectrum of the helicity operator

-/

/-- For the invariant measure on a massive orbit, the spectrum of the helicity operator of a
particle of spin `n / 2` consists of the helicities `n / 2 - l`, for `l = 0, 1, …, n`. -/
lemma spectrum_helicityOperator_massiveOrbitMeasure :
    spectrum ℂ (helicityOperator (massiveOrbitMeasure hm ht) n) =
      Set.range fun l : Fin (n + 1) => (n / 2 : ℂ) - l := by
  ext z
  constructor
  · intro hz
    have h := spectrum.subset_polynomial_aeval (helicityOperator (massiveOrbitMeasure hm ht) n)
      (∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k))) ⟨z, hz, rfl⟩
    rw [aeval_helicityOperator_massiveOrbitMeasure_prod_eq_zero n hm ht, spectrum.zero_eq,
      Set.mem_singleton_iff] at h
    beta_reduce at h
    rw [Polynomial.eval_prod] at h
    obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hl
    exact ⟨l, hl.symm⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, helicityProjection (massiveOrbitMeasure hm ht) n l f ≠ 0 := by
      by_contra h
      push Not at h
      exact helicityProjection_massiveOrbitMeasure_ne_zero n hm ht l (ContinuousLinearMap.ext h)
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h0 : u.val (helicityProjection (massiveOrbitMeasure hm ht) n l f) = 0 := by
      rw [hu, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        helicityOperator_helicityProjection_apply _ n l f
          (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht f), sub_self]
    have h1 := congrArg (fun T => T (helicityProjection (massiveOrbitMeasure hm ht) n l f))
      u.inv_mul
    simp only [mul_apply_eq_comp, h0, map_zero, one_apply_eq_self] at h1
    exact hf h1.symm

end Lorentz.ISL2C
