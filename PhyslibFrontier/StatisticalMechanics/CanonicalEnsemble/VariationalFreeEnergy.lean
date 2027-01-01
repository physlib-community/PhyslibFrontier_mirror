/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.Finite

/-!

# The Gibbs variational principle

## i. Overview

Take a system with finitely many microstates `i` of energy `Eᵢ` at temperature `T`. Any probability
distribution `p` on the microstates has a free energy `F[p] = ∑ᵢ pᵢ Eᵢ + k_B T ∑ᵢ pᵢ log pᵢ`, its
mean energy minus `T` times its entropy. Let `q` be the Gibbs distribution and `Z` the
partition function. At positive temperature, the free energy of `q` is the Helmholtz free energy
`-k_B T log Z`. The free energy of `p` exceeds it by `k_B T` times the relative entropy of `p` to
`q`. This relative entropy is `D(p‖q) = ∑ᵢ pᵢ log (pᵢ / qᵢ)`.

Relative entropy is nonnegative, and it vanishes only for equal distributions. So the Gibbs
distribution is the only minimizer of the free energy, and the minimum is `-k_B T log Z`.

A distribution is given here as a probability measure `P` on the microstates, with
`pᵢ = P.real {i}`. The Gibbs distribution is the measure `μProd`, and the relative entropy is
Mathlib's Kullback–Leibler divergence `klDiv`.

The results on the minimum need `T > 0`. At `T = 0` the library sets the inverse temperature to
zero, which makes `μProd` the uniform distribution. This generally differs from the zero-temperature
limit, which is uniform on the ground states.

## ii. Key results

- `CanonicalEnsemble.variationalFreeEnergy` : the free energy of a distribution.
- `CanonicalEnsemble.variationalFreeEnergy_sub_helmholtzFreeEnergy` : the excess free energy is
  `k_B T` times the relative entropy to the Gibbs distribution.
- `CanonicalEnsemble.variationalFreeEnergy_sub_variationalFreeEnergy_μProd` : the same for the
  excess over the free energy of the Gibbs distribution.
- `CanonicalEnsemble.helmholtzFreeEnergy_le_variationalFreeEnergy` : the Gibbs variational
  principle.
- `CanonicalEnsemble.variationalFreeEnergy_eq_helmholtzFreeEnergy_iff` : the Gibbs distribution is
  the only minimizer.

## iii. Table of contents

- A. The free energy of a distribution
- B. The variational principle

## iv. References

* Statistical Mechanics: Week 4 Complete Teaching Packet, Princeton University, Physics 511,
  [Theory, section 5](https://bernevig.lab.princeton.edu/teaching/phy511-week04.pdf#page=25),
  equations (43) to (46). [ref: princeton_phy511_week4]

-/

@[expose] public noncomputable section

open Real Temperature InformationTheory MeasureTheory

namespace CanonicalEnsemble

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] (kB : BoltzmannConstant)
  (𝓒 : CanonicalEnsemble ι)

/-!

## A. The free energy of a distribution

-/

/-- The free energy `∑ᵢ pᵢ Eᵢ + k_B T ∑ᵢ pᵢ log pᵢ` of a distribution `P` on finitely many
microstates, where `pᵢ = P.real {i}` and `Eᵢ` is the energy of microstate `i`. It has this meaning
when `P` is a probability measure and single microstates are measurable. The distribution need not
be the equilibrium one (cf. Princeton Physics 511, equation (43) [ref: princeton_phy511_week4]). -/
def variationalFreeEnergy (T : Temperature) (P : Measure ι) : ℝ :=
  ∑ i, P.real {i} * 𝓒.energy i + kB * T.val * ∑ i, P.real {i} * log (P.real {i})

variable [MeasurableSingletonClass ι] [IsFinite 𝓒]

/-- The free energy of the Gibbs distribution is the mean energy minus the temperature times the
entropy. -/
lemma variationalFreeEnergy_μProd (T : Temperature) :
    𝓒.variationalFreeEnergy kB T (𝓒.μProd kB T) =
      𝓒.meanEnergy kB T - T.val * 𝓒.shannonEntropy kB T := by
  simp_rw [variationalFreeEnergy, μProd_of_fintype, meanEnergy_of_fintype, shannonEntropy,
    mul_comm (𝓒.probability kB T _) (𝓒.energy _)]
  ring

/-!

## B. The variational principle

-/

variable [Nonempty ι] (P : Measure ι) [IsProbabilityMeasure P] {T : Temperature}

/-- At positive temperature, the free energy of a distribution exceeds the Helmholtz free energy by
`k_B T` times its relative entropy to the Gibbs distribution
(cf. Princeton Physics 511, equation (44) [ref: princeton_phy511_week4]). -/
lemma variationalFreeEnergy_sub_helmholtzFreeEnergy (hT : 0 < T.val) :
    𝓒.variationalFreeEnergy kB T P - 𝓒.helmholtzFreeEnergy kB T =
      kB * T.val * (klDiv P (𝓒.μProd kB T)).toReal := by
  have hlog (i : ι) : P.real {i} * log (P.real {i} / 𝓒.probability kB T i) =
      P.real {i} * log (P.real {i}) - P.real {i} * log (𝓒.probability kB T i) := by
    rcases eq_or_ne (P.real {i}) 0 with h | h
    · simp [h]
    · rw [log_div h (𝓒.probability_pos kB T i).ne', mul_sub]
  have hβ : (kB : ℝ) * T.val * T.β kB = 1 := by
    have hT' : (T.val : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [mul_right_comm, kB_mul_beta kB T hT, one_div_mul_cancel hT']
  simp_rw [toReal_klDiv_μProd, hlog, Finset.sum_sub_distrib,
    𝓒.sum_mul_log_probability kB T (fun i => P.real {i}) (by simp), variationalFreeEnergy,
    helmholtzFreeEnergy_def, partitionFunction_def, IsFinite.dof_eq_zero (𝓒 := 𝓒), pow_zero,
    div_one, mul_comm (P.real _) (𝓒.energy _)]
  linear_combination (-∑ i, 𝓒.energy i * P.real {i}) * hβ

/-- At positive temperature, no distribution has a smaller free energy than the Helmholtz free
energy `-k_B T log Z`, where `Z` is the partition function
(cf. Princeton Physics 511, equation (46) [ref: princeton_phy511_week4]). -/
lemma helmholtzFreeEnergy_le_variationalFreeEnergy (hT : 0 < T.val) :
    𝓒.helmholtzFreeEnergy kB T ≤ 𝓒.variationalFreeEnergy kB T P := by
  rw [← sub_nonneg, 𝓒.variationalFreeEnergy_sub_helmholtzFreeEnergy kB P hT]
  exact mul_nonneg (mul_nonneg kB.val_pos.le T.val.coe_nonneg) ENNReal.toReal_nonneg

/-- At positive temperature, the Gibbs distribution is the only distribution whose free energy is
the Helmholtz free energy
(cf. Princeton Physics 511, equation (46) [ref: princeton_phy511_week4]). -/
lemma variationalFreeEnergy_eq_helmholtzFreeEnergy_iff (hT : 0 < T.val) :
    𝓒.variationalFreeEnergy kB T P = 𝓒.helmholtzFreeEnergy kB T ↔ P = 𝓒.μProd kB T := by
  have hkT : (kB : ℝ) * T.val ≠ 0 := (mul_pos kB.val_pos (by exact_mod_cast hT)).ne'
  rw [← sub_eq_zero, 𝓒.variationalFreeEnergy_sub_helmholtzFreeEnergy kB P hT,
    mul_eq_zero_iff_left hkT, ENNReal.toReal_eq_zero_iff, or_iff_left (𝓒.klDiv_μProd_ne_top kB P T),
    klDiv_eq_zero_iff]

/-- At positive temperature, the free energy of the Gibbs distribution is the Helmholtz free
energy. -/
lemma variationalFreeEnergy_μProd_eq_helmholtzFreeEnergy (hT : 0 < T.val) :
    𝓒.variationalFreeEnergy kB T (𝓒.μProd kB T) = 𝓒.helmholtzFreeEnergy kB T :=
  (𝓒.variationalFreeEnergy_eq_helmholtzFreeEnergy_iff kB _ hT).mpr rfl

/-- At positive temperature, the free energy of a distribution exceeds the free energy of the Gibbs
distribution by `k_B T` times its relative entropy to the Gibbs distribution
(cf. Princeton Physics 511, equation (44) [ref: princeton_phy511_week4]). -/
lemma variationalFreeEnergy_sub_variationalFreeEnergy_μProd (hT : 0 < T.val) :
    𝓒.variationalFreeEnergy kB T P - 𝓒.variationalFreeEnergy kB T (𝓒.μProd kB T) =
      kB * T.val * (klDiv P (𝓒.μProd kB T)).toReal := by
  rw [𝓒.variationalFreeEnergy_μProd_eq_helmholtzFreeEnergy kB hT,
    𝓒.variationalFreeEnergy_sub_helmholtzFreeEnergy kB P hT]

end CanonicalEnsemble
