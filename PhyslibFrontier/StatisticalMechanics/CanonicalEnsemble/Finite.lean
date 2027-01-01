/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite

/-!

# The Gibbs distribution of a finite canonical ensemble

## i. Overview

The Gibbs distribution `μProd` of a canonical ensemble with finitely many microstates gives every
microstate a positive probability. So the relative entropy of any probability distribution to it is
finite, and it is the sum `∑ᵢ pᵢ log (pᵢ / qᵢ)` over the microstates. Here `pᵢ` is the probability
of microstate `i` in the given distribution and `qᵢ` its probability in the Gibbs distribution.

These results hold at every temperature. At zero temperature the library sets the inverse
temperature to zero, so there `μProd` is the uniform distribution.

The relative entropy is Mathlib's Kullback–Leibler divergence `klDiv`.

## ii. Key results

- `CanonicalEnsemble.absolutelyContinuous_μProd` : every measure on the microstates is absolutely
  continuous with respect to the Gibbs distribution.
- `CanonicalEnsemble.klDiv_μProd_ne_top` : the relative entropy to the Gibbs distribution is finite.
- `CanonicalEnsemble.toReal_klDiv_μProd` : the relative entropy to the Gibbs distribution as a sum.

## iii. Table of contents

- A. Relative entropy to the Gibbs distribution

## iv. References

* Statistical Mechanics: Week 4 Complete Teaching Packet, Princeton University, Physics 511,
  [Theory, section 5](https://bernevig.lab.princeton.edu/teaching/phy511-week04.pdf#page=26),
  equation (45). [ref: princeton_phy511_week4]

-/

@[expose] public noncomputable section

open Real Temperature InformationTheory MeasureTheory

namespace CanonicalEnsemble

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
  (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒] (P : Measure ι)

/-!

## A. Relative entropy to the Gibbs distribution

-/

/-- Every measure on the microstates is absolutely continuous with respect to the Gibbs
distribution. -/
lemma absolutelyContinuous_μProd (T : Temperature) : P ≪ 𝓒.μProd kB T := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  suffices s = ∅ by rw [this, measure_empty]
  refine Set.eq_empty_of_forall_notMem fun i hi => (𝓒.probability_pos kB T i).ne' ?_
  rw [← μProd_of_fintype, measureReal_def,
    measure_mono_null (Set.singleton_subset_iff.mpr hi) hs, ENNReal.toReal_zero]

variable [IsProbabilityMeasure P]

/-- The relative entropy of a probability distribution on the microstates to the Gibbs distribution
is finite. -/
lemma klDiv_μProd_ne_top (T : Temperature) : klDiv P (𝓒.μProd kB T) ≠ ⊤ :=
  klDiv_ne_top (𝓒.absolutelyContinuous_μProd kB P T) .of_finite

/-- The relative entropy of a probability distribution `P` to the Gibbs distribution is
`∑ᵢ pᵢ log (pᵢ / qᵢ)`, where `pᵢ = P.real {i}` and `qᵢ` is the Gibbs probability of
microstate `i`. -/
lemma toReal_klDiv_μProd (T : Temperature) : (klDiv P (𝓒.μProd kB T)).toReal =
    ∑ i, P.real {i} * log (P.real {i} / 𝓒.probability kB T i) := by
  have hac := 𝓒.absolutelyContinuous_μProd kB P T
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : P.real {i} = (P.rnDeriv (𝓒.μProd kB T) i).toReal * 𝓒.probability kB T i := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P _ hac]
    rw [measureReal_def, withDensity_apply _ (measurableSet_singleton i), lintegral_singleton,
      ENNReal.toReal_mul, ← measureReal_def, μProd_of_fintype]
  rw [smul_eq_mul, llr, eq_div_of_mul_eq (𝓒.probability_pos kB T i).ne' hd.symm]

end CanonicalEnsemble
