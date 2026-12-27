/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Basic
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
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
`A_S(q, p) = q·Q + p·P`.

The Weyl relations, `W_S(0) = 1`, `W_S(x)* = W_S(-x)` and
`W_S(x) W_S(y) = e^{-iΠ(x, y)/2} W_S(x + y)`, are proved in Section C by computing on
wavefunctions. They make `W_S` a Weyl system, `WeylSystem.schrodingerRepresentation`.

Section D shows that pure shifts `W_S(0, t p)` and the matrix elements of pure plane waves
`W_S(t q, 0)` depend continuously on `t`; this gives the regularity of the Schrödinger
representation. That `W_S(t x)` really is the exponential `e^{it A̅_S(x)}` of the closed field
operator is shown, in terms of generators, in `WeylSystem.generator_schrodingerRepresentation`.

## ii. Key results

- `weylOperator` : the Weyl operator `W_S(q, p)` on `L²(ℝⁿ)`.
- `weylOperator_apply_ae` :
  `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)` for almost every `r`.
- `norm_weylOperator_apply` : `W_S(q, p)` preserves the norm.
- `weylOperator_mul_weylOperator` : `W_S(x) W_S(y) = e^{-iΠ(x, y)/2} W_S(x + y)`.
- `star_weylOperator` : the adjoint of `W_S(x)` is `W_S(-x)`.
- `weylOperator_mem_unitary` : `W_S(x)` is unitary.
- `continuous_weylOperator_zero_smul_apply` : shifts `W_S(0, t p)` are continuous in `t`.
- `continuous_inner_weylOperator_smul_zero` : the matrix elements of plane waves `W_S(t q, 0)` are
  continuous in `t`.

## iii. Table of contents

- A. The Weyl operator
- B. The action on wavefunctions
- C. The Weyl relations
- D. Continuity of pure shifts and pure plane waves

## iv. References

* H. Weyl, Quantenmechanik und Gruppentheorie, Z. Phys. 46 (1927), 1–46, Part II, §§ 6–7,
  pp. 25–33 (unitary Weyl operators and the Weyl form of the canonical commutation relations),
  <https://link.springer.com/content/pdf/10.1007/BF02055756.pdf#page=25>. [ref: weyl_1927]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. Its Theorem 3.2 states that the Weyl operators
  `W_S(q, p)` form an irreducible regular representation of the canonical commutation relations.
  [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.1 (the Weyl relations `W_S(x) W_S(y) = e^{-iΠ(x, y)/2} W_S(x + y)`, with
  the same sign of the phase as here),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS1. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations, the
  exponentiated form of the canonical commutation relations). [ref: hall2013quantum]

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
wavefunction of the same norm. It is `e^{i(q·Q + p·P)}` in the sense of
`WeylSystem.generator_schrodingerRepresentation`. -/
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

/-!

## C. The Weyl relations

-/

/-- The Weyl operator of the origin of phase space is the identity: no shift and no phase. -/
@[simp]
lemma weylOperator_zero : weylOperator (0 : Space n × Space n) = 1 := by
  ext1 ψ
  rw [one_apply_eq_self, ext_iff]
  filter_upwards [weylOperator_apply_ae 0 ψ] with r h
  simp [h]

/-- The Weyl relations of the Schrödinger representation,
`W_S(x) W_S(y) = e^{-iΠ(x, y)/2} W_S(x + y)`. Applying `W_S(q', p')` and then `W_S(q, p)` shifts
a wavefunction by `p + p'` and multiplies it by the plane wave of `W_S(x + y)`, up to the constant
phase `e^{i(q'·p - q·p')/2} = e^{-iΠ(x, y)/2}`. -/
lemma weylOperator_mul_weylOperator (x y : Space n × Space n) :
    weylOperator x * weylOperator y =
      cexp (-(I * Space.symplecticForm n x y) / 2) • weylOperator (x + y) := by
  ext1 ψ
  rw [mul_apply_eq_comp, _root_.smul_apply, ext_iff]
  filter_upwards [weylOperator_apply_ae x (weylOperator y ψ),
    (measurePreserving_add_right volume x.2).quasiMeasurePreserving.ae_eq_comp
      (weylOperator_apply_ae y ψ), coeFn_smul (cexp (-(I * Space.symplecticForm n x y) / 2))
      (weylOperator (x + y) ψ), weylOperator_apply_ae (x + y) ψ] with r h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← exp_add,
    ← exp_add, Prod.fst_add, Prod.snd_add, add_assoc r x.2 y.2]
  congr 2
  simp only [Space.symplecticForm_apply, inner_add_left, inner_add_right, inner_smul_right,
    real_inner_comm x.2 y.1]
  push_cast
  ring

/-- Shifting by `p` and then back by `-p` undoes the shift, and the phases cancel:
`W_S(x) W_S(-x) = 1`. -/
lemma weylOperator_mul_weylOperator_neg (x : Space n × Space n) :
    weylOperator x * weylOperator (-x) = 1 := by
  rw [weylOperator_mul_weylOperator, map_neg, Space.symplecticForm_isAlt n x, add_neg_cancel,
    weylOperator_zero]
  simp

/-- The adjoint of the Weyl operator `W_S(x)` is `W_S(-x)`. Since `W_S(x)` preserves norms,
`W_S(x)* W_S(x) = 1`, and by the Weyl relations `W_S(-x)` is a right inverse of `W_S(x)`. -/
lemma star_weylOperator (x : Space n × Space n) :
    star (weylOperator x) = weylOperator (-x) := by
  have hiso : star (weylOperator x) * weylOperator x = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (norm_weylOperator_apply x)
  rw [← mul_one (star _), ← weylOperator_mul_weylOperator_neg x, ← mul_assoc, hiso, one_mul]

/-- Each Weyl operator `W_S(x)` is unitary, with inverse `W_S(-x)`, so the Schrödinger
representation maps phase space into the unitary operators on `L²(ℝⁿ)`. -/
lemma weylOperator_mem_unitary (x : Space n × Space n) :
    weylOperator x ∈ unitary (SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n) := by
  rw [Unitary.mem_iff, star_weylOperator]
  refine ⟨?_, weylOperator_mul_weylOperator_neg x⟩
  simpa using weylOperator_mul_weylOperator_neg (-x)

/-!

## D. Continuity of pure shifts and pure plane waves

The Weyl operator `W_S(0, p)` only shifts a wavefunction by `p`, and `W_S(q, 0)` only multiplies it
by the plane wave `e^{iq·r}`. Both act continuously as `p` or `q` is varied along a line.

-/

/-- Shifting a wavefunction by `t p` depends continuously on `t`: if the state `ψ(t)` depends
continuously on `t`, so does `W_S(0, t p) ψ(t)`, the state shifted by `t p`. This is the continuity
of translations in `L²(ℝⁿ)`. -/
lemma continuous_weylOperator_zero_smul_apply (p : Space n) {ψ : ℝ → SpaceDHilbertSpace n}
    (hψ : Continuous ψ) : Continuous fun t : ℝ => weylOperator ((0 : Space n), t • p) (ψ t) := by
  let T : C(ℝ, C(Space n, Space n)) :=
    ContinuousMap.curry ⟨fun tr : ℝ × Space n => tr.2 + tr.1 • p, by fun_prop⟩
  have hT (t : ℝ) : MeasurePreserving (T t) volume volume :=
    measurePreserving_add_right volume (t • p)
  refine (hψ.compMeasurePreservingLp T.continuous hT ENNReal.ofNat_ne_top).congr fun t => ?_
  rw [ext_iff]
  filter_upwards [Lp.coeFn_compMeasurePreserving (ψ t) (hT t),
    weylOperator_apply_ae ((0 : Space n), t • p) (ψ t)] with r h1 h2
  rw [h1, h2]
  simp [T]

/-- The matrix elements `⟨φ, W_S(t q, 0) ψ⟩ = ∫ φ(r)* e^{itq·r} ψ(r) dr` of the plane-wave
multiplication depend continuously on `t`, by dominated convergence with the integrable bound
`|φ(r)| |ψ(r)|`. -/
lemma continuous_inner_weylOperator_smul_zero (q : Space n) (φ ψ : SpaceDHilbertSpace n) :
    Continuous fun t : ℝ => ⟪φ, weylOperator (t • q, (0 : Space n)) ψ⟫_ℂ := by
  have h (t : ℝ) : ⟪φ, weylOperator (t • q, (0 : Space n)) ψ⟫_ℂ =
      ∫ r, starRingEnd ℂ (φ r) * (cexp ((t * ⟪q, r⟫_ℝ : ℝ) * I) * ψ r) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weylOperator_apply_ae (t • q, (0 : Space n)) ψ] with r hr
    simp only [hr, smul_zero, add_zero, real_inner_smul_left, RCLike.inner_apply]
    ring
  simp only [h]
  refine continuous_of_dominated (bound := fun r => ‖φ r‖ * ‖ψ r‖) (fun t => ?_)
    (fun t => Filter.Eventually.of_forall fun r => ?_) ?_
    (Filter.Eventually.of_forall fun r => by fun_prop)
  · exact (Lp.aestronglyMeasurable φ).star.mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable ψ))
  · simp [Complex.norm_exp]
  · simpa [mul_comm] using (L2.integrable_inner (𝕜 := ℂ) φ ψ).norm

end

end QuantumMechanics
