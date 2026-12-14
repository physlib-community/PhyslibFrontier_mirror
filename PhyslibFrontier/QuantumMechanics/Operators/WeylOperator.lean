/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Basic
/-!

# The Weyl operators of the Schrödinger representation

## i. Overview

Heuristically, the Weyl operator `e^{i(q·Q + p·P)}` shifts a wavefunction by `p` and multiplies
it by a plane wave of wavevector `q`. We take the resulting formula as the definition of the
Weyl operator of the Schrödinger representation:
`(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)`.
The phase `e^{iq·p/2}` is what makes the Weyl relations
`W_S(x) W_S(y) = e^{-iΠ(x, y)/2} W_S(x + y)` hold with the symplectic form `Π` of
`Space.symplecticForm`. We use units with `ℏ = 1`.

Translating a wavefunction and multiplying it by a phase do not change its norm, so `W_S(q, p)` is
a bounded operator on the whole Hilbert space `L²(ℝⁿ)`, unlike the field operator
`A_S(q, p) = q·Q + p·P`. That `W_S(t x)` really is the exponential `e^{it A̅_S(x)}` of the closed
field operator, and that the Weyl relations hold, are not proved here.

## ii. Key results

- `weylOperator` : the Weyl operator `W_S(q, p)` on `L²(ℝⁿ)`.
- `weylOperator_apply_ae` :
  `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)` for almost every `r`.
- `norm_weylOperator_apply` : `W_S(q, p)` preserves the norm.

## iii. Table of contents

- A. The Weyl operator
- B. The action on wavefunctions

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Chapter 14. [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

noncomputable section

open Complex MeasureTheory
open SpaceDHilbertSpace
open scoped InnerProductSpace

variable {n : ℕ}

/-!

## A. The Weyl operator

-/

/-- The Weyl operator `W_S(q, p)` of the Schrödinger representation, defined by its action on
wavefunctions, `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)` (units `ℏ = 1`). Shifting a
square-integrable wavefunction and multiplying it by a phase gives a square-integrable
wavefunction of the same norm. It is meant to be `e^{i(q·Q + p·P)}`, but that identification is
not proved here. -/
def weylOperator (x : Space n × Space n) : SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  have hT := measurePreserving_add_right volume x.2
  have hmem (ψ : SpaceDHilbertSpace n) :
      MemHS (fun r => cexp (⟪x.1, r + (1 / 2 : ℝ) • x.2⟫_ℝ * I) * ψ (r + x.2)) := by
    refine MemHS.mono ((Lp.memLp ψ).comp_measurePreserving hT) ?_
      (Filter.Eventually.of_forall fun r => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Lp.aestronglyMeasurable ψ).comp_measurePreserving hT)
    · simp [norm_exp_ofReal_mul_I]
  LinearIsometry.toContinuousLinearMap
    { toFun ψ := mk (hmem ψ)
      map_add' ψ φ := by
        rw [← mk_add, mk_eq_iff]
        filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add ψ φ)] with r hr
        simp only [Function.comp_apply] at hr
        rw [Pi.add_apply, hr, Pi.add_apply, mul_add]
      map_smul' c ψ := by
        rw [RingHom.id_apply, ← mk_const_smul, mk_eq_iff]
        filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c ψ)] with r hr
        simp only [Function.comp_apply] at hr
        rw [Pi.smul_apply, hr, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
      norm_map' ψ := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_mk _),
          ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) hT]
        congr 1
        refine eLpNorm_congr_norm_ae (hmem ψ).aestronglyMeasurable
          ((Lp.aestronglyMeasurable ψ).comp_measurePreserving hT)
          (Filter.Eventually.of_forall fun r => ?_)
        simp [norm_exp_ofReal_mul_I] }

/-!

## B. The action on wavefunctions

-/

/-- The Weyl operator acts on a wavefunction as `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)`,
for almost every position `r`. -/
lemma weylOperator_apply_ae (x : Space n × Space n) (ψ : SpaceDHilbertSpace n) :
    weylOperator x ψ =ᵐ[volume]
      fun r => cexp (⟪x.1, r + (1 / 2 : ℝ) • x.2⟫_ℝ * I) * ψ (r + x.2) := by
  simp only [weylOperator, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact coeFn_mk _

/-- The Weyl operator preserves the norm of every state. -/
@[simp]
lemma norm_weylOperator_apply (x : Space n × Space n) (ψ : SpaceDHilbertSpace n) :
    ‖weylOperator x ψ‖ = ‖ψ‖ := by
  rw [weylOperator, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

end

end QuantumMechanics
