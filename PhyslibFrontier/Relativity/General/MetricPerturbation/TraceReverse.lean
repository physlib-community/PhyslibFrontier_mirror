/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.Divergence
public import PhyslibFrontier.Relativity.General.MetricPerturbation.Trace
/-!

# Trace reversal of a metric perturbation

## i. Overview

Subtracting half the trace times the background metric reverses the sign of the trace in
four spacetime dimensions. This choice of coefficient also simplifies the linearized Einstein
tensor in harmonic gauge, even in other dimensions.

## ii. Key results

- `MetricPerturbation.trace_traceReverse` : the trace after trace reversal in any dimension.
- `MetricPerturbation.traceReverse_traceReverse` : trace reversal is its own inverse in four
  spacetime dimensions.
- `MetricPerturbation.dAlembertian_traceReverse` : component formula for the wave operator
  on the trace-reversed perturbation.

## iii. Table of contents

- A. Trace reversal
- B. Derivatives and the wave operator
- C. Divergence of the trace-reversed perturbation

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2,
  trace reversal between (2.6) and (2.7).
  <https://arxiv.org/pdf/gr-qc/0501041#page=5>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime
open scoped minkowskiMatrix

namespace GeneralRelativity.MetricPerturbation

variable {d : ℕ}

/-!

## A. Trace reversal

-/

/-- Trace reversal subtracts half the trace of the original metric perturbation `h` times
the background Minkowski metric `η` from the perturbation. -/
noncomputable def traceReverse (h : MetricPerturbation d) : MetricPerturbation d where
  val x μ ν := h x μ ν - 1 / 2 * η μ ν * h.trace x
  symm' x μ ν := by
    rw [h.symm x μ ν, ← Matrix.transpose_apply η, minkowskiMatrix.eq_transpose]

lemma traceReverse_apply (h : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h.traceReverse x μ ν = h x μ ν - 1 / 2 * η μ ν * h.trace x := rfl

/-- Trace reversal subtracts the Minkowski metric times the gauge parameter's divergence
from the usual gauge shift of the metric perturbation. -/
lemma traceReverse_gaugeTransform (ξ : SpaceTime d → Lorentz.CoVector d)
    (h : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (gaugeTransform ξ h).traceReverse x μ ν = h.traceReverse x μ ν +
      ∂_ μ (fun y => ξ y ν) x + ∂_ ν (fun y => ξ y μ) x -
      η μ ν * ∑ ρ, η ρ ρ * ∂_ ρ (fun y => ξ y ρ) x := by
  rw [traceReverse_apply, gaugeTransform_apply, trace_gaugeTransform, traceReverse_apply]
  ring

@[simp]
lemma traceReverse_zero : (0 : MetricPerturbation d).traceReverse = 0 := by
  ext
  simp [traceReverse_apply]

/-- Trace reversal respects superposition. -/
@[simp]
lemma traceReverse_add (h k : MetricPerturbation d) :
    (h + k).traceReverse = h.traceReverse + k.traceReverse := by
  ext
  simp only [traceReverse_apply, add_apply, trace_add, Pi.add_apply]
  ring

/-- Trace reversal leaves a traceless perturbation unchanged. -/
lemma traceReverse_of_trace_eq_zero {h : MetricPerturbation d} (ht : h.trace = 0) :
    h.traceReverse = h := by
  ext
  simp [traceReverse_apply, ht]

/-- In `d` spatial dimensions trace reversal multiplies the trace by `(1 - (d : ℝ)) / 2`. -/
lemma trace_traceReverse (h : MetricPerturbation d) (x : SpaceTime d) :
    h.traceReverse.trace x = (1 - (d : ℝ)) / 2 * h.trace x := by
  have diag (μ : Fin 1 ⊕ Fin d) : η μ μ * (1 / 2 * η μ μ * h.trace x) = 1 / 2 * h.trace x := by
    rw [mul_assoc (1 / 2 : ℝ), mul_left_comm, ← mul_assoc (η μ μ),
      minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]
  rw [trace_eq_sum h.traceReverse]
  simp only [traceReverse_apply, mul_sub, diag, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [trace_eq_sum]
  ring

/-- In four spacetime dimensions trace reversal negates the trace. -/
@[simp]
lemma trace_traceReverse_eq_neg (h : MetricPerturbation 3) : h.traceReverse.trace = -h.trace := by
  funext x
  rw [trace_traceReverse, Pi.neg_apply]
  norm_num

/-- In four spacetime dimensions reversing the trace twice recovers the original field. -/
@[simp]
lemma traceReverse_traceReverse (h : MetricPerturbation 3) : h.traceReverse.traceReverse = h := by
  ext
  simp only [traceReverse_apply, trace_traceReverse_eq_neg, Pi.neg_apply]
  ring

/-!

## B. Derivatives and the wave operator

-/

variable {h : MetricPerturbation d}

lemma contDiff_traceReverse {n : WithTop ℕ∞} (hh : ContDiff ℝ n h.val) :
    ContDiff ℝ n h.traceReverse.val :=
  contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν =>
    (contDiff_component hh μ ν).sub (contDiff_const.mul (contDiff_trace hh))

lemma deriv_traceReverse (hh : ContDiff ℝ 1 h.val) (ρ μ ν : Fin 1 ⊕ Fin d) :
    ∂_ ρ (fun y => h.traceReverse y μ ν) = fun y =>
      ∂_ ρ (fun z => h z μ ν) y - 1 / 2 * η μ ν * ∂_ ρ h.trace y :=
  deriv_sub_const_mul ρ _ ((contDiff_component hh μ ν).differentiable one_ne_zero)
    ((contDiff_trace hh).differentiable one_ne_zero)

/-- The wave operator on each trace-reversed component equals the wave operator on the
original perturbation component minus half the corresponding Minkowski metric component
times the wave operator on the perturbation’s trace. -/
lemma dAlembertian_traceReverse (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) :
    dAlembertian (fun y => h.traceReverse y μ ν) x =
      dAlembertian (fun y => h y μ ν) x - 1 / 2 * η μ ν * dAlembertian h.trace x := by
  simp only [dAlembertian_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [deriv_traceReverse (hh.of_le (by simp)), deriv_sub_const_mul ρ _
    (differentiable_deriv ρ _ (contDiff_component hh μ ν))
    (differentiable_deriv ρ _ (contDiff_trace hh))]
  ring

/-!

## C. Divergence of the trace-reversed perturbation

-/

/-- Trace reversal subtracts half the gradient of the metric perturbation’s trace
from its divergence. -/
lemma divergence_traceReverse (hh : ContDiff ℝ 1 h.val)
    (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    h.traceReverse.divergence x ν =
      h.divergence x ν - 1 / 2 * ∂_ ν h.trace x := by
  simp only [divergence_apply, deriv_traceReverse hh, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single ν]
  · rw [mul_assoc (1 / 2 : ℝ), mul_left_comm, ← mul_assoc (η ν ν),
      minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]
  · intro μ _ hμ
    simp [minkowskiMatrix.off_diag_zero hμ]
  · simp

/-- A gauge transformation shifts the divergence of the trace-reversed perturbation by
  the wave operator applied to the gauge parameter. -/
lemma divergence_traceReverse_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ)) (hh : ContDiff ℝ 1 h.val)
    (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    (gaugeTransform ξ h).traceReverse.divergence x ν =
      h.traceReverse.divergence x ν + dAlembertian (fun y => ξ y ν) x := by
  rw [divergence_traceReverse (contDiff_gaugeTransform hξ hh), divergence_traceReverse hh,
    deriv_trace_gaugeTransform hξ hh, divergence_apply, divergence_apply, dAlembertian_apply]
  simp only [deriv_trace hh, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_gaugeTransform hξ hh, deriv_commute μ ν _ (hξ μ)]
  ring

end GeneralRelativity.MetricPerturbation
