/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.Generator
/-!

# Smooth vectors of a Weyl system

## i. Overview

A regular Weyl system on a Hilbert space has a field operator `Φ(x)` for each phase-space vector
`x`, the generator of `t ↦ W(t x)`. Field operators are unbounded, and each has its own domain. To
multiply them one needs states on which all of them act, and which they map to states of the same
kind.

The smooth vectors are such states. A state `ψ` is a smooth vector if `W(x) ψ` is a smooth function
of the phase-space vector `x`.

On a smooth vector the field operator is a directional derivative at the origin of phase space,
`Φ(x) ψ = -i ∂ₓ W(0) ψ`. Here `∂ₓ W(z) ψ` is the derivative of `W(z) ψ` in the direction `x`, taken
at the point `z`. The Weyl relations carry the derivative at the origin to every other point `z`.
This shows that `Φ(x) ψ` is again a smooth vector. It also gives the commutator of two field
operators.

On a finite-dimensional phase space the smooth vectors of a regular Weyl system are dense. For any
state `ψ` and any smooth function `f` that vanishes outside a bounded region, the superposition
`∫ f(x) W(x) ψ dμ(x)` over the phase-space volume `μ` is a smooth vector. When `f` is
concentrated near `x = 0` and has integral one, the superposition is close to `ψ`.

## ii. Key results

- `WeylSystem.smoothVectors` : the states `ψ` for which `W(x) ψ` is smooth in `x`.
- `WeylSystem.apply_mem_smoothVectors` : Weyl operators map smooth vectors to smooth vectors.
- `WeylSystem.mem_graph_generator_of_mem_smoothVectors` : on a smooth vector the field operator is
  a directional derivative of the Weyl operators.
- `WeylSystem.fderiv_apply_mem_smoothVectors` : the directional derivatives of the Weyl operators
  at the origin map smooth vectors to smooth vectors.
- `WeylSystem.fderiv_apply_fderiv_apply` : two of these derivatives in turn on a smooth vector.
- `WeylSystem.fderiv_apply_fderiv_apply_sub` : the canonical commutation relations, in terms of
  derivatives of the Weyl operators.
- `WeylSystem.integral_smul_apply_mem_smoothVectors` : smooth superpositions of the states `W(x) ψ`
  are smooth vectors.
- `WeylSystem.dense_smoothVectors` : for a regular Weyl system the smooth vectors are dense.

## iii. Table of contents

- A. Smooth vectors
- B. The field operators on smooth vectors
- C. Smooth vectors are dense

## iv. References

* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (smoothed states in the proof of Stone's theorem). [ref: Reed1972]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operators of a regular representation),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex

/-- The smoothness exponent `∞`. The notation of `ContDiff` also reserves `ω`, the form here. -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (W : WeylSystem ω (H →L[ℂ] H))

/-!

## A. Smooth vectors

-/

/-- The smooth vectors of a Weyl system on a Hilbert space. These are the states `ψ` for which
`W(x) ψ` is a smooth function of the phase-space vector `x`. -/
def smoothVectors : Submodule ℂ H where
  carrier := {ψ | ContDiff ℝ ∞ fun x => W x ψ}
  add_mem' hψ hφ := by simpa using ContDiff.add hψ hφ
  zero_mem' := by simpa using contDiff_const
  smul_mem' c ψ hψ := by simpa using ContDiff.const_smul c hψ

lemma mem_smoothVectors_iff {ψ : H} : ψ ∈ W.smoothVectors ↔ ContDiff ℝ ∞ fun x => W x ψ :=
  Iff.rfl

variable {W} in
/-- For a smooth vector `ψ`, the state `W(x) ψ` is differentiable in the phase-space vector `x`. -/
lemma differentiable_of_mem_smoothVectors {ψ : H} (hψ : ψ ∈ W.smoothVectors) :
    Differentiable ℝ fun x => W x ψ :=
  ((W.mem_smoothVectors_iff).1 hψ).differentiable (by simp)

/-- On a finite-dimensional phase space, every Weyl operator maps smooth vectors to smooth
vectors. -/
lemma apply_mem_smoothVectors [FiniteDimensional ℝ V] (y : V) {ψ : H}
    (hψ : ψ ∈ W.smoothVectors) : W y ψ ∈ W.smoothVectors := by
  have hω : ContDiff ℝ ∞ fun x => ω x y := (ω.flip y).toContinuousLinearMap.contDiff
  have hphase : ContDiff ℝ ∞ fun x => exp (-(I * ω x y) / 2) :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp hω)).neg.div_const 2).cexp
  have hshift := ((W.mem_smoothVectors_iff).1 hψ).comp (contDiff_id.add (contDiff_const (c := y)))
  refine (W.mem_smoothVectors_iff).2 (contDiffOn_univ.1
    ((hphase.smul hshift).contDiffOn.congr fun x _ => ?_))
  rw [← mul_apply_eq_comp, apply_mul_apply]
  rfl

/-!

## B. The field operators on smooth vectors

-/

/-- On a smooth vector `ψ`, the generator of `t ↦ W(t x)` acts as `-i` times the derivative of
`W(z) ψ` in the direction `x` at the origin `z = 0` of phase space. -/
lemma mem_graph_generator_of_mem_smoothVectors (x : V) {ψ : H} (hψ : ψ ∈ W.smoothVectors) :
    (ψ, -I • fderiv ℝ (fun z => W z ψ) 0 x) ∈ (W.generator x).graph := by
  have h := HasFDerivAt.hasLineDerivAt (differentiable_of_mem_smoothVectors hψ 0).hasFDerivAt x
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero] at h
  rw [mem_graph_generator_iff]
  refine (h.const_smul (-I)).congr fun t => ?_
  rw [mul_inv, mul_comm, mul_smul, inv_I, ← ofReal_inv, coe_smul]
  simp

/-- The Weyl relations carry the derivative of `W(z) ψ` at the origin of phase space to every other
point `z`. For a smooth vector `ψ`, let `∂ₓ W(z) ψ` be the derivative in the direction `x` at `z`.
Then `W(z) (∂ₓ W(0) ψ) = ∂ₓ W(z) ψ - (i ω(z, x) / 2) W(z) ψ`. -/
lemma apply_fderiv_apply (x z : V) {ψ : H} (hψ : ψ ∈ W.smoothVectors) :
    W z (fderiv ℝ (fun y => W y ψ) 0 x) =
      fderiv ℝ (fun y => W y ψ) z x - (I * ω z x / 2) • W z ψ := by
  have hd := differentiable_of_mem_smoothVectors hψ
  have hleft := ((W z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasFDerivAt.hasLineDerivAt (hd 0).hasFDerivAt x)
  have hphase : HasDerivAt (fun t : ℝ => exp (-(I * ω z x) / 2 * t)) (-(I * ω z x) / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-(I * ω z x) / 2)).cexp
  have hright := hphase.smul (HasFDerivAt.hasLineDerivAt (hd z).hasFDerivAt x)
  refine (hleft.unique (hright.congr_of_eventuallyEq (.of_forall fun t => ?_))).trans ?_
  · simp only [Function.comp_apply, zero_add, ContinuousLinearMap.coe_restrictScalars',
      Pi.smul_apply']
    rw [← mul_apply_eq_comp, apply_mul_apply, smul_apply, map_smul]
    congr 2
    push_cast [smul_eq_mul]
    ring
  · simp [neg_div, sub_eq_add_neg]

/-- For a smooth vector `ψ` and a phase-space vector `x`, the derivative of `W(z) ψ` in the
direction `x` at `z = 0` is again a smooth vector. -/
lemma fderiv_apply_mem_smoothVectors [FiniteDimensional ℝ V] (x : V) {ψ : H}
    (hψ : ψ ∈ W.smoothVectors) : fderiv ℝ (fun z => W z ψ) 0 x ∈ W.smoothVectors := by
  have hs := (W.mem_smoothVectors_iff).1 hψ
  have hω : ContDiff ℝ ∞ fun z => ω z x := (ω.flip x).toContinuousLinearMap.contDiff
  have hphase : ContDiff ℝ ∞ fun z => I * ω z x / 2 :=
    (contDiff_const.mul (ofRealCLM.contDiff.comp hω)).div_const 2
  have hderiv : ContDiff ℝ ∞ fun z => fderiv ℝ (fun y => W y ψ) z x :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  exact (W.mem_smoothVectors_iff).2 (contDiffOn_univ.1
    ((hderiv.sub (hphase.smul hs)).contDiffOn.congr fun z _ => W.apply_fderiv_apply x z hψ))

/-- Taking the derivatives of the Weyl operators at the origin in the directions `y` and then `x` on
a smooth vector `ψ` gives a second derivative and a term from the Weyl relations. Let `∂ₓ` and
`∂_y` be the derivatives in the directions `x` and `y`. Then
`∂ₓ W(0) (∂_y W(0) ψ) = ∂ₓ ∂_y W(0) ψ - (i ω(x, y) / 2) ψ`. -/
lemma fderiv_apply_fderiv_apply [FiniteDimensional ℝ V] (x y : V) {ψ : H}
    (hψ : ψ ∈ W.smoothVectors) :
    fderiv ℝ (fun z => W z (fderiv ℝ (fun z => W z ψ) 0 y)) 0 x =
      fderiv ℝ (fderiv ℝ fun z => W z ψ) 0 x y - (I * ω x y / 2) • ψ := by
  have hd := differentiable_of_mem_smoothVectors hψ
  have hd' := differentiable_of_mem_smoothVectors (W.fderiv_apply_mem_smoothVectors y hψ)
  have hs := (((W.mem_smoothVectors_iff).1 hψ).fderiv_right (m := 1) (by simp)).differentiable
    one_ne_zero
  have hsecond := (HasFDerivAt.hasLineDerivAt (hs 0).hasFDerivAt x).clm_apply
    (hasDerivAt_const (0 : ℝ) y)
  have hphase : HasDerivAt (fun t : ℝ => (t : ℂ) * (I * ω x y / 2)) (I * ω x y / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I * ω x y / 2)
  have hsub := hsecond.sub (hphase.smul (HasFDerivAt.hasLineDerivAt (hd 0).hasFDerivAt x))
  refine ((HasFDerivAt.hasLineDerivAt (hd' 0).hasFDerivAt x).unique
    (hsub.congr_of_eventuallyEq (.of_forall fun t => ?_))).trans (by simp)
  simp only [zero_add, W.apply_fderiv_apply y _ hψ, Pi.sub_apply, Pi.smul_apply', map_smul,
    LinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  congr 2
  ring

/-- The canonical commutation relations in terms of derivatives of the Weyl operators, for an
antisymmetric form. For a smooth vector `ψ`, the derivatives `∂ₓ` and `∂_y` in the directions `x`
and `y` satisfy `∂ₓ W(0) (∂_y W(0) ψ) - ∂_y W(0) (∂ₓ W(0) ψ) = -i ω(x, y) ψ`. -/
lemma fderiv_apply_fderiv_apply_sub [FiniteDimensional ℝ V] (hω : ω.IsAlt) (x y : V) {ψ : H}
    (hψ : ψ ∈ W.smoothVectors) :
    fderiv ℝ (fun z => W z (fderiv ℝ (fun z => W z ψ) 0 y)) 0 x -
      fderiv ℝ (fun z => W z (fderiv ℝ (fun z => W z ψ) 0 x)) 0 y = -(I * ω x y) • ψ := by
  have hsmooth := (W.mem_smoothVectors_iff).1 hψ
  have hsymm : fderiv ℝ (fderiv ℝ fun z => W z ψ) 0 x y = _ :=
    ContDiffAt.isSymmSndFDerivAt (n := ∞) (ContDiff.contDiffAt hsmooth) (by simp) x y
  rw [W.fderiv_apply_fderiv_apply x y hψ, W.fderiv_apply_fderiv_apply y x hψ, hsymm,
    sub_sub_sub_cancel_left, ← sub_smul, ← LinearMap.IsAlt.neg hω x y]
  congr 1
  push_cast
  ring

/-!

## C. Smooth vectors are dense

-/

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open MeasureTheory in
open scoped Convolution in
/-- Let `W` be a regular Weyl system with an antisymmetric form on a finite-dimensional phase space.
For every state `ψ` and every smooth function `f` that vanishes outside a bounded region, the
superposition `∫ f(x) W(x) ψ dμ(x)` over the phase-space volume `μ` is a smooth vector. -/
lemma integral_smul_apply_mem_smoothVectors (hω : ω.IsAlt) (hW : W.IsRegular)
    (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : HasCompactSupport f) (ψ : H) : ∫ x, f x • W x ψ ∂μ ∈ W.smoothVectors := by
  have hcont := hW.continuous_apply hω ψ
  let g : V → V → ℂ := fun y u => f (-u) * exp (I * ω y u / 2)
  have hωs : ContDiff ℝ ∞ fun p : V × V => ω p.1 p.2 :=
    ((LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ω).toContinuousLinearMap.contDiff.comp
      contDiff_fst).clm_apply contDiff_snd
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (ofRealCLM.contDiff.comp (hf.comp contDiff_snd.neg)).mul
      ((contDiff_const.mul (ofRealCLM.contDiff.comp hωs)).div_const 2).cexp
  have hconv := contDiffOn_convolution_right_with_param_comp (μ := μ)
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] H →L[ℝ] H).flip contDiffOn_id isOpen_univ
    (hfs.isCompact.neg) (g := g) (fun y u _ hu => by
      simp [g, image_eq_zero_of_notMem_tsupport (fun h => hu (Set.mem_neg.2 h))])
    hcont.locallyIntegrable hg.contDiffOn
  refine (W.mem_smoothVectors_iff).2 (contDiffOn_univ.1 (hconv.congr fun y _ => ?_))
  have hint : Integrable (fun x => f x • W x ψ) μ :=
    (hf.continuous.smul hcont).integrable_of_hasCompactSupport hfs.smul_right
  rw [← (W y).integral_comp_comm hint, convolution_def]
  refine Eq.trans ?_ (integral_add_right_eq_self _ y)
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [g, id, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    sub_add_cancel_right, neg_neg, map_neg, ofReal_neg, mul_neg]
  rw [← coe_smul, map_smul, ← mul_apply_eq_comp, apply_mul_apply, smul_apply, smul_smul,
    add_comm x y]

omit [MeasurableSpace V] [BorelSpace V] in
/-- For a regular Weyl system with an antisymmetric form on a finite-dimensional phase space, the
smooth vectors are dense, so every state is a limit of smooth vectors. -/
lemma dense_smoothVectors (hω : ω.IsAlt) (hW : W.IsRegular) :
    Dense (W.smoothVectors : Set H) := by
  borelize V
  refine fun ψ => Metric.mem_closure_iff.2 fun ε hε => ?_
  have hcont : Continuous fun x => W (-x) ψ := (hW.continuous_apply hω ψ).comp continuous_neg
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) (ε / 2)
    (half_pos hε)
  let f : ContDiffBump (0 : V) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let μ : MeasureTheory.Measure V := .addHaar
  refine ⟨_, W.integral_smul_apply_mem_smoothVectors hω hW μ (f.contDiff_normed (μ := μ))
    f.hasCompactSupport_normed ψ, ?_⟩
  have h := f.dist_normed_convolution_le (μ := μ) (x₀ := 0) hcont.aestronglyMeasurable
    fun x hx => (hball hx).le
  rw [MeasureTheory.convolution_lsmul] at h
  simp only [zero_sub, neg_neg, neg_zero, apply_zero, one_apply_eq_self] at h
  rw [dist_comm]
  exact h.trans_lt (half_lt_self hε)

end WeylSystem

end QuantumMechanics
