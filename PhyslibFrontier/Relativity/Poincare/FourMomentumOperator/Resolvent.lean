/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Basic
/-!

# The resolvent of the four-momentum operator

## i. Overview

The spectrum of an observable is the set of its possible measured values. A complex number `z`
lies outside the spectrum when the observable minus `z` has a bounded inverse, the resolvent. Here
we build this inverse for the four-momentum operator along a four-vector `a` on the one-particle
Hilbert space.

The four-momentum operator along `a` multiplies the wave function at the four-momentum `k` by
`⟪k, a⟫ₘ`. Take a complex number `z` that keeps a positive distance `δ` from every value
`⟪k, a⟫ₘ` on the orbit. Then multiplying the wave function by `(⟪k, a⟫ₘ - z)⁻¹` gives a bounded
operator, of norm at most `δ⁻¹`. This is the resolvent at `z`. It maps every state into the domain
of the four-momentum operator. It is a two-sided inverse of the four-momentum operator minus `z`.
So the operator minus `z` is a bijection from its domain onto the Hilbert space, and `z` is not in
the spectrum.

Take an orbit in the causal future of the origin, and `a` in the causal future too. Then `⟪k, a⟫ₘ`
has a lower bound on the orbit. Real numbers below this bound keep a positive distance from all
its values. The file `SpectrumCondition.lean` uses them to show the spectrum condition.

## ii. Key results

- `Lorentz.ISL2C.memLp_inv_sub_smul` : dividing a wave function by `⟪k, a⟫ₘ - z` keeps it
  square integrable.
- `Lorentz.ISL2C.fourMomentumResolvent` : the resolvent of the four-momentum operator.
- `Lorentz.ISL2C.coeFn_fourMomentumResolvent` : it multiplies the wave function by
  `(⟪k, a⟫ₘ - z)⁻¹`.
- `Lorentz.ISL2C.norm_fourMomentumResolvent_apply_le` : its norm is at most the inverse distance
  of `z` from the values `⟪k, a⟫ₘ`.
- `Lorentz.ISL2C.fourMomentumResolvent_apply_mem_domain` : it maps into the domain of the
  four-momentum operator.
- `Lorentz.ISL2C.fourMomentumOperator_fourMomentumResolvent_sub_smul` : it is a right inverse of
  the four-momentum operator minus `z`.
- `Lorentz.ISL2C.fourMomentumResolvent_fourMomentumOperator_sub_smul` : it is a left inverse.
- `Lorentz.ISL2C.bijective_fourMomentumOperator_sub_smul` : the four-momentum operator minus `z`
  is a bijection from its domain onto the Hilbert space.
- `Lorentz.ISL2C.norm_le_mul_norm_fourMomentumOperator_sub_smul` : its inverse is bounded.

## iii. Table of contents

- A. The resolvent
- B. The inverse of the four-momentum operator minus `z`

## iv. References

* Wikipedia, Resolvent formalism, introduction, the resolvent `R(z; A) = (A - zI)⁻¹` of an
  operator `A`, which carries its spectral properties.
  <https://en.wikipedia.org/wiki/Resolvent_formalism> [ref: wikipedia_resolvent_formalism]
* Wikipedia, Self-adjoint operator, section Spectral theorem, subsection Multiplication operator
  form of the spectral theorem, multiplication by a real measurable function and its spectrum.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Multiplication_operator_form_of_the_spectral_theorem>
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open LorentzGroup MeasureTheory Filter
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (μ : Measure (MulAction.orbit (restricted 3) q))

/-!

## A. The resolvent

-/

/-- Let the complex number `z` keep a distance at least `δ > 0` from the component `⟪k, a⟫ₘ` of the
four-momentum `k` along the four-vector `a`. Dividing a spin state `v` by `⟪k, a⟫ₘ - z` multiplies
its norm at most by `δ⁻¹`. -/
private lemma norm_inv_sub_smul_le {a : SpaceTime 3} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {k : MulAction.orbit (restricted 3) q} (h : δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) (v : E) :
    ‖((⟪(k : Vector 3), a⟫ₘ : ℂ) - z)⁻¹ • v‖ ≤ δ⁻¹ * ‖v‖ := by
  rw [norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h) (norm_nonneg _)

/-- Let the complex number `z` keep a positive distance from every value `⟪k, a⟫ₘ` of the component
along the four-vector `a` on the orbit. Multiply the wave function of a state `f` at each
four-momentum `k` by `(⟪k, a⟫ₘ - z)⁻¹`. The result is still square integrable. -/
lemma memLp_inv_sub_smul {a : SpaceTime 3} {z : ℂ}
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) (f : Lp E 2 μ) :
    MemLp (fun k : MulAction.orbit (restricted 3) q =>
      ((⟪(k : Vector 3), a⟫ₘ : ℂ) - z)⁻¹ • f k) 2 μ := by
  obtain ⟨δ, hδ, h⟩ := hz
  refine (Lp.memLp f).of_le_mul (c := δ⁻¹)
    ((Measurable.aestronglyMeasurable (by fun_prop)).smul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun k => norm_inv_sub_smul_le hδ (h k) _)

/-- The resolvent of the four-momentum operator along the four-vector `a`, at a complex number `z`
at a positive distance from every value `⟪k, a⟫ₘ` on the orbit. It multiplies the wave function at
each four-momentum `k` by `(⟪k, a⟫ₘ - z)⁻¹`. -/
def fourMomentumResolvent (a : SpaceTime 3) (z : ℂ)
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) :
    Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun f := (memLp_inv_sub_smul μ hz f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with k hk
        rw [hk, Pi.add_apply, Pi.add_apply, smul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with k hk
        rw [hk, Pi.smul_apply, Pi.smul_apply, smul_comm] }
    (by
      obtain ⟨δ, hδ, h⟩ := hz
      refine ⟨δ⁻¹, fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
      filter_upwards [(memLp_inv_sub_smul μ ⟨δ, hδ, h⟩ f).coeFn_toLp] with k hk
      rw [LinearMap.coe_mk, AddHom.coe_mk, hk]
      exact norm_inv_sub_smul_le hδ (h k) _)

variable {μ}

/-- At almost every four-momentum `k`, the resolvent of the four-momentum operator along the
four-vector `a` at the complex number `z` multiplies the wave function of a state `f` by
`(⟪k, a⟫ₘ - z)⁻¹`. -/
lemma coeFn_fourMomentumResolvent {a : SpaceTime 3} {z : ℂ}
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) (f : Lp E 2 μ) :
    fourMomentumResolvent μ a z hz f =ᵐ[μ]
      fun k => ((⟪(k : Vector 3), a⟫ₘ : ℂ) - z)⁻¹ • f k :=
  (memLp_inv_sub_smul μ hz f).coeFn_toLp

/-- Let the complex number `z` keep a distance at least `δ > 0` from every value `⟪k, a⟫ₘ` of the
component along the four-vector `a` on the orbit. Apply the resolvent of the four-momentum operator
along `a` at `z` to a state `f`. The result has norm at most `δ⁻¹` times the norm of `f`. -/
lemma norm_fourMomentumResolvent_apply_le {a : SpaceTime 3} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k : MulAction.orbit (restricted 3) q, δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖)
    (f : Lp E 2 μ) :
    ‖fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f‖ ≤ δ⁻¹ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_fourMomentumResolvent ⟨δ, hδ, h⟩ f] with k hk
  rw [hk]
  exact norm_inv_sub_smul_le hδ (h k) _

/-!

## B. The inverse of the four-momentum operator minus `z`

-/

/-- The resolvent of the four-momentum operator along the four-vector `a` maps every state `f`
into the domain of the four-momentum operator along `a`. -/
lemma fourMomentumResolvent_apply_mem_domain {a : SpaceTime 3} {z : ℂ}
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) (f : Lp E 2 μ) :
    fourMomentumResolvent μ a z hz f ∈ (fourMomentumOperator μ a).domain := by
  obtain ⟨δ, hδ, h⟩ := hz
  refine ((Lp.memLp f).add ((Lp.memLp (fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f)).const_smul
    z)).ae_eq ?_
  filter_upwards [coeFn_fourMomentumResolvent ⟨δ, hδ, h⟩ f] with k hk
  have hne : (⟪(k : Vector 3), a⟫ₘ : ℂ) - z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h k))
  rw [Pi.add_apply, Pi.smul_apply, hk, smul_smul]
  linear_combination (norm := module) -(mul_inv_cancel₀ hne) • f k

/-- The resolvent of the four-momentum operator along the four-vector `a` at `z` is a right inverse
of the four-momentum operator minus `z`. Apply the four-momentum operator to the resolvent of a
state `f` and subtract `z` times the resolvent of `f`. This gives back `f`. -/
lemma fourMomentumOperator_fourMomentumResolvent_sub_smul {a : SpaceTime 3} {z : ℂ}
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) (f : Lp E 2 μ) :
    fourMomentumOperator μ a
        ⟨fourMomentumResolvent μ a z hz f, fourMomentumResolvent_apply_mem_domain hz f⟩ -
      z • fourMomentumResolvent μ a z hz f = f := by
  obtain ⟨δ, hδ, h⟩ := hz
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (fourMomentumOperator μ a
      ⟨fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f, fourMomentumResolvent_apply_mem_domain _ f⟩)
      (z • fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f),
    coeFn_fourMomentumOperator μ a
      ⟨fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f, fourMomentumResolvent_apply_mem_domain _ f⟩,
    Lp.coeFn_smul z (fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f),
    coeFn_fourMomentumResolvent ⟨δ, hδ, h⟩ f] with k h1 h2 h3 h4
  have hne : (⟪(k : Vector 3), a⟫ₘ : ℂ) - z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h k))
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, ← sub_smul, smul_smul, mul_inv_cancel₀ hne,
    one_smul]

/-- The resolvent of the four-momentum operator along the four-vector `a` at `z` is a left inverse
of the four-momentum operator minus `z`. Take a state `f` of the domain of the four-momentum
operator. Apply the four-momentum operator to `f` and subtract `z` times `f`. The resolvent maps
the result back to `f`. -/
lemma fourMomentumResolvent_fourMomentumOperator_sub_smul {a : SpaceTime 3} {z : ℂ}
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) (f : (fourMomentumOperator (E := E) μ a).domain) :
    fourMomentumResolvent μ a z hz (fourMomentumOperator μ a f - z • (f : Lp E 2 μ)) = f := by
  obtain ⟨δ, hδ, h⟩ := hz
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumResolvent ⟨δ, hδ, h⟩
      (fourMomentumOperator μ a f - z • (f : Lp E 2 μ)),
    Lp.coeFn_sub (fourMomentumOperator μ a f) (z • (f : Lp E 2 μ)),
    coeFn_fourMomentumOperator μ a f, Lp.coeFn_smul z (f : Lp E 2 μ)] with k h1 h2 h3 h4
  have hne : (⟪(k : Vector 3), a⟫ₘ : ℂ) - z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h k))
  rw [h1, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, ← sub_smul, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

/-- Let the complex number `z` keep a positive distance from every value `⟪k, a⟫ₘ` of the component
along the four-vector `a` on the orbit. Then the four-momentum operator along `a` minus `z` is a
bijection from its domain onto the one-particle Hilbert space. -/
lemma bijective_fourMomentumOperator_sub_smul {a : SpaceTime 3} {z : ℂ}
    (hz : ∃ δ > 0, ∀ k : MulAction.orbit (restricted 3) q,
      δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖) :
    Function.Bijective fun f : (fourMomentumOperator (E := E) μ a).domain =>
      fourMomentumOperator μ a f - z • (f : Lp E 2 μ) := by
  refine ⟨fun f g hfg => Subtype.ext ?_, fun g =>
    ⟨⟨_, fourMomentumResolvent_apply_mem_domain hz g⟩,
      fourMomentumOperator_fourMomentumResolvent_sub_smul hz g⟩⟩
  rw [← fourMomentumResolvent_fourMomentumOperator_sub_smul hz f,
    ← fourMomentumResolvent_fourMomentumOperator_sub_smul hz g]
  exact congrArg _ hfg

/-- Let the complex number `z` keep a distance at least `δ > 0` from every value `⟪k, a⟫ₘ` of the
component along the four-vector `a` on the orbit. Take a state `f` of the domain of the
four-momentum operator along `a`. Apply the operator to `f` and subtract `z` times `f`. The norm of
`f` is at most `δ⁻¹` times the norm of the result. -/
lemma norm_le_mul_norm_fourMomentumOperator_sub_smul {a : SpaceTime 3} {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ)
    (h : ∀ k : MulAction.orbit (restricted 3) q, δ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    ‖(f : Lp E 2 μ)‖ ≤ δ⁻¹ * ‖fourMomentumOperator μ a f - z • (f : Lp E 2 μ)‖ := by
  conv_lhs => rw [← fourMomentumResolvent_fourMomentumOperator_sub_smul ⟨δ, hδ, h⟩ f]
  exact norm_fourMomentumResolvent_apply_le hδ h _

end Lorentz.ISL2C
