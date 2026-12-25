/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Operators.SchrodingerRepresentationField
public import PhyslibFrontier.QuantumMechanics.Operators.WeylOperator.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
/-!

# The Weyl operators on Schwartz functions

## i. Overview

The Weyl operator `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)` shifts a wavefunction and
multiplies it by a plane wave. Both operations turn a Schwartz function into a Schwartz function.
So `W_S(x)` maps the domain of the field operator `A_S(q, p) = q·Q + p·P` into itself.

On a Schwartz function `f` the Weyl operators along a phase-space vector `x = (q, p)` can be
differentiated directly, and the field operator appears: `d/dt W_S(t x) f = i W_S(t x) A_S(x) f`.
This is the equation of motion expected of `W_S(t x) = e^{it A_S(x)}`. We prove it at each position
`r`, and for the matrix elements between Schwartz functions. The second form is used in
`WeylSystem.generator_schrodingerRepresentation` to show that the closure of `A_S(x)` generates the
group `t ↦ W_S(t x)`.

## ii. Key results

- `weylOperatorSchwartzCLM` : the Weyl operator acting on Schwartz functions.
- `weylOperator_schwartzEquiv` : it agrees with the Weyl operator on `L²(ℝⁿ)`.
- `weylOperator_mem_schwartzSubmodule` : `W_S(x)` maps Schwartz functions to Schwartz functions.
- `hasDerivAt_weylOperatorSchwartzCLM_apply` : `d/dt (W_S(t x) f)(r) = i (W_S(t x) A_S(x) f)(r)`.
- `hasDerivAt_inner_weylOperator_smul` : `d/dt ⟨g, W_S(t x) f⟩ = i ⟨g, W_S(t x) A_S(x) f⟩`.

## iii. Table of contents

- A. The Weyl operator on Schwartz functions
- B. The equation of motion on Schwartz functions

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operator of a phase-space vector `x` as the self-adjoint
  generator of the group `t ↦ W_S(t x)`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations).
  [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

noncomputable section

open Complex MeasureTheory
open SpaceDHilbertSpace SchwartzSubmodule
open scoped InnerProductSpace SchwartzMap

variable {n : ℕ}

/-!

## A. The Weyl operator on Schwartz functions

-/

/-- The Weyl operator `W_S(q, p)` of the Schrödinger representation acting on Schwartz functions:
a shift by `p`, followed by multiplication by the plane wave `e^{iq·(r + p/2)}`. -/
def weylOperatorSchwartzCLM (x : Space n × Space n) : 𝓢(Space n, ℂ) →L[ℂ] 𝓢(Space n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun r : Space n => cexp (⟪x.1, r + (1 / 2 : ℝ) • x.2⟫_ℝ * I)) ∘L
    SchwartzMap.compSubConstCLM ℂ (-x.2)

/-- The Weyl operator acts on a Schwartz function as
`(W_S(q, p) f)(r) = e^{iq·(r + p/2)} f(r + p)`, at every position `r`. -/
lemma weylOperatorSchwartzCLM_apply (x : Space n × Space n) (f : 𝓢(Space n, ℂ)) (r : Space n) :
    weylOperatorSchwartzCLM x f r =
      cexp (⟪x.1, r + (1 / 2 : ℝ) • x.2⟫_ℝ * I) * f (r + x.2) := by
  have hphase : (fun r : Space n =>
      cexp (⟪x.1, r + (1 / 2 : ℝ) • x.2⟫_ℝ * I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp
      ((Function.hasTemperateGrowth_inner_right x.1).comp
        (Function.HasTemperateGrowth.id.add (.const ((1 / 2 : ℝ) • x.2))))
  rw [weylOperatorSchwartzCLM, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hphase, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
    smul_eq_mul]

/-- On a state given by a Schwartz function, the Weyl operator on `L²(ℝⁿ)` acts as the Weyl
operator on Schwartz functions. -/
lemma weylOperator_schwartzEquiv (x : Space n × Space n) (f : 𝓢(Space n, ℂ)) :
    weylOperator x (schwartzEquiv volume f) =
      schwartzEquiv volume (weylOperatorSchwartzCLM x f) := by
  rw [ext_iff]
  filter_upwards [weylOperator_apply_ae x (schwartzEquiv volume f),
    (measurePreserving_add_right volume x.2).quasiMeasurePreserving.ae_eq_comp
      (schwartzEquiv_coe_ae f), schwartzEquiv_coe_ae (μ := volume) (weylOperatorSchwartzCLM x f)]
    with r h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, weylOperatorSchwartzCLM_apply]

/-- The Weyl operators map the Schwartz functions, the domain of the field operators, into
themselves. -/
lemma weylOperator_mem_schwartzSubmodule (x : Space n × Space n) {ψ : SpaceDHilbertSpace n}
    (hψ : ψ ∈ SchwartzSubmodule n) : weylOperator x ψ ∈ SchwartzSubmodule n := by
  obtain ⟨f, hf⟩ := (schwartzEquiv volume).surjective ⟨ψ, hψ⟩
  obtain rfl : (schwartzEquiv volume f : SpaceDHilbertSpace n) = ψ := congrArg Subtype.val hf
  rw [weylOperator_schwartzEquiv]
  exact Subtype.coe_prop _

/-!

## B. The equation of motion on Schwartz functions

-/

/-- The equation of motion of the Weyl operators on Schwartz functions. For a phase-space vector
`x = (q, p)`, a Schwartz function `f`, a position `r` and every time `t`,
`d/dt (W_S(t x) f)(r) = i (W_S(t x) A_S(x) f)(r)`, where `A_S(x) = q·Q + p·P` is the field
operator. Differentiating the plane wave of `W_S(t x)` gives the position part `q·Q`, and
differentiating the shift gives the momentum part `p·P`. -/
lemma hasDerivAt_weylOperatorSchwartzCLM_apply (x : Space n × Space n) (f : 𝓢(Space n, ℂ))
    (r : Space n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => weylOperatorSchwartzCLM (s • x) f r)
      (I * weylOperatorSchwartzCLM (t • x) (schrodingerRepresentationFieldCLM x f) r) t := by
  have hshift : HasDerivAt (fun s : ℝ => r + s • x.2) x.2 t := by
    simpa using ((hasDerivAt_id t).smul_const x.2).const_add r
  have hf := (f.differentiable (r + t • x.2)).hasFDerivAt.comp_hasDerivAt t hshift
  have hphase : HasDerivAt (fun s : ℝ => ⟪s • x.1, r + (1 / 2 : ℝ) • s • x.2⟫_ℝ)
      ⟪x.1, r + t • x.2⟫_ℝ t := by
    have h := ((hasDerivAt_id t).mul_const ⟪x.1, r⟫_ℝ).add
      (((hasDerivAt_id t).pow 2).mul_const (1 / 2 * ⟪x.1, x.2⟫_ℝ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [inner_add_right, inner_smul_right]
      ring
    · simp [inner_add_right, inner_smul_right, inner_smul_left]
      ring
  simp only [weylOperatorSchwartzCLM_apply, schrodingerRepresentationFieldCLM_apply_eq_fderiv]
  refine ((hphase.ofReal_comp.mul_const I).cexp.mul hf).congr_deriv ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Function.comp_apply]
  linear_combination (cexp (⟪t • x.1, r + (1 / 2 : ℝ) • t • x.2⟫_ℝ * I) *
    fderiv ℝ f (r + t • x.2) x.2) * I_sq

/-- The equation of motion for matrix elements of the Weyl operators between Schwartz functions.
For a phase-space vector `x = (q, p)`, two Schwartz functions `f` and `g` and every time `t`,
`d/dt ⟨g, W_S(t x) f⟩ = i ⟨g, W_S(t x) A_S(x) f⟩`, where `A_S(x) = q·Q + p·P` is the field
operator. The derivative can be taken under the integral over the position `r`, because
`|g(r)| · sup |A_S(x) f|` is integrable and bounds the integrand of the right-hand side at all
times. -/
lemma hasDerivAt_inner_weylOperator_smul (x : Space n × Space n) (f g : 𝓢(Space n, ℂ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪(schwartzEquiv volume g : SpaceDHilbertSpace n),
        weylOperator (s • x) (schwartzEquiv volume f)⟫_ℂ)
      (I * ⟪(schwartzEquiv volume g : SpaceDHilbertSpace n), weylOperator (t • x)
        (schwartzEquiv volume (schrodingerRepresentationFieldCLM x f))⟫_ℂ) t := by
  have hcont (h : 𝓢(Space n, ℂ)) : Continuous fun r => starRingEnd ℂ (g r) * h r := by fun_prop
  have hbound (h : 𝓢(Space n, ℂ)) (s : ℝ) (r : Space n) :
      ‖starRingEnd ℂ (g r) * weylOperatorSchwartzCLM (s • x) h r‖ ≤
        ‖g r‖ * SchwartzMap.seminorm ℝ 0 0 h := by
    rw [weylOperatorSchwartzCLM_apply, norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul,
      RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ h _) (norm_nonneg _)
  have hint (h : 𝓢(Space n, ℂ)) :
      Integrable fun r => ‖g r‖ * SchwartzMap.seminorm ℝ 0 0 h := g.integrable.norm.mul_const _
  simp only [weylOperator_schwartzEquiv, ← Submodule.coe_inner, schwartzEquiv_inner]
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
    (F := fun s r => starRingEnd ℂ (g r) * weylOperatorSchwartzCLM (s • x) f r)
    (F' := fun s r => I * (starRingEnd ℂ (g r) *
      weylOperatorSchwartzCLM (s • x) (schrodingerRepresentationFieldCLM x f) r))
    (bound := fun r => ‖g r‖ * SchwartzMap.seminorm ℝ 0 0 (schrodingerRepresentationFieldCLM x f))
    Filter.univ_mem (.of_forall fun s => (hcont _).aestronglyMeasurable)
    ((hint f).mono' (hcont _).aestronglyMeasurable (.of_forall (hbound f t)))
    ((hcont _).const_mul I).aestronglyMeasurable (.of_forall fun r s _ => ?_) (hint _)
    (.of_forall fun r s _ => ?_)).2
  · rw [norm_mul, norm_I, one_mul]
    exact hbound _ s r
  · exact ((hasDerivAt_weylOperatorSchwartzCLM_apply x f r s).const_mul _).congr_deriv
      (mul_left_comm _ _ _)

end

end QuantumMechanics
