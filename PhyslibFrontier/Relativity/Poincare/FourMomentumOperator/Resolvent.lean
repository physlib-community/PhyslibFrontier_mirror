/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.AwayFromOrbitComponents
/-!

# The resolvent of the four-momentum operator

## i. Overview

The spectrum of an observable is the set of its possible measured values. A complex number `z`
lies outside the spectrum when the observable minus `z` has a bounded inverse, the resolvent. Here
we build this inverse for the four-momentum operator along a four-vector `a` on the one-particle
Hilbert space.

The four-momentum operator along `a` multiplies the wave function at the four-momentum `k` by
`⟪k, a⟫ₘ`. Take a complex number `z` that keeps a positive distance `δ` from every value
`⟪k, a⟫ₘ` on the orbit. This is the condition `Vector.AwayFromOrbitComponents`. Then multiplying
the wave function by `(⟪k, a⟫ₘ - z)⁻¹` gives a bounded operator, of norm at most `δ⁻¹`. This is
the resolvent at `z`. It maps every state into the domain of the four-momentum operator. It is a
two-sided inverse of the four-momentum operator minus `z`. So the operator minus `z` is a bijection
from its domain onto the Hilbert space, and `z` is not in the spectrum.

Take an orbit in the causal future of the origin, and `a` in the causal future too. Then `⟪k, a⟫ₘ`
has a lower bound on the orbit. Real numbers below this bound keep a positive distance from all
its values. The file `SpectrumCondition.lean` uses them to show the spectrum condition.

The values `⟪k, a⟫ₘ` are real. So every complex number `z` with nonzero imaginary part keeps the
distance `|z.im|` from them. The four-momentum operator minus such a `z` is then a bijection onto
the Hilbert space. This is the usual test that a symmetric operator is self-adjoint.

The resolvents obey the standard identities. The first resolvent identity relates the resolvents
at two points `z` and `w`. Resolvents along any two four-vectors commute. Each resolvent also
commutes with every component of the four-momentum. The adjoint of the resolvent at `z` is the
resolvent at the complex conjugate of `z`.

The resolvent is covariant under the Poincaré group. A Poincaré transformation turns the
resolvent along `a` into the resolvent along the Lorentz-transformed four-vector. Translations
commute with it.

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
- `Lorentz.ISL2C.norm_fourMomentumResolvent_apply_le_of_im_ne_zero` : at a complex number `z`
  with nonzero imaginary part, the resolvent has norm at most `|z.im|⁻¹`.
- `Lorentz.ISL2C.bijective_fourMomentumOperator_sub_smul_of_im_ne_zero` : for a complex number
  `z` with nonzero imaginary part, the four-momentum operator minus `z` is a bijection from its
  domain onto the Hilbert space.
- `Lorentz.ISL2C.fourMomentumResolvent_sub_fourMomentumResolvent` : the first resolvent identity.
- `Lorentz.ISL2C.fourMomentumResolvent_fourMomentumResolvent_comm` : resolvents along any two
  four-vectors commute.
- `Lorentz.ISL2C.fourMomentumOperator_fourMomentumResolvent_comm` : a resolvent commutes with
  every component of the four-momentum.
- `Lorentz.ISL2C.adjoint_fourMomentumResolvent` : the adjoint of the resolvent at `z` is the
  resolvent at the complex conjugate of `z`.
- `Lorentz.ISL2C.inducedUnitaryRepresentation_fourMomentumResolvent` : Poincaré covariance of the
  resolvent.
- `Lorentz.ISL2C.inducedUnitaryRepresentation_ofTranslation_fourMomentumResolvent` : translations
  commute with the resolvent.

## iii. Table of contents

- A. The resolvent
- B. The inverse of the four-momentum operator minus `z`
- C. Complex numbers off the real axis
- D. Resolvent identities
- E. Poincaré covariance

## iv. References

* Wikipedia, Resolvent formalism, introduction, the resolvent `R(z; A) = (A - zI)⁻¹` of an
  operator `A`, which carries its spectral properties.
  <https://en.wikipedia.org/wiki/Resolvent_formalism> [ref: wikipedia_resolvent_formalism]
* Wikipedia, Resolvent formalism, section Resolvent identity, the first resolvent identity
  `R(z; A) - R(w; A) = (z - w) R(z; A) R(w; A)`.
  <https://en.wikipedia.org/wiki/Resolvent_formalism#Resolvent_identity>
  [ref: wikipedia_resolvent_formalism]
* Wikipedia, Self-adjoint operator, section Spectral theorem, subsection Multiplication operator
  form of the spectral theorem, multiplication by a real measurable function and its spectrum.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Multiplication_operator_form_of_the_spectral_theorem>
  [ref: wikipedia_self_adjoint_operator]
* Wikipedia, Self-adjoint operator, section Spectrum of self-adjoint operators, a symmetric
  operator `A` with `A - λ` and `A - λ̄` bijective is self-adjoint, and the adjoint of its
  resolvent at `λ` is the resolvent at `λ̄`.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Spectrum_of_self-adjoint_operators>
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory Filter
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
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ) :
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
    (hz : Vector.AwayFromOrbitComponents q a z) :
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
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ) :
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
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ) :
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
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ) :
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
    (hz : Vector.AwayFromOrbitComponents q a z)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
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
    (hz : Vector.AwayFromOrbitComponents q a z) :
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

/-!

## C. Complex numbers off the real axis

-/

/-- Apply the resolvent of the four-momentum operator along the four-vector `a` to a state `f`, at
a complex number `z` with nonzero imaginary part. The result has norm at most `|z.im|⁻¹` times the
norm of `f`. -/
lemma norm_fourMomentumResolvent_apply_le_of_im_ne_zero {a : SpaceTime 3} {z : ℂ}
    (hz : z.im ≠ 0) (f : Lp E 2 μ) :
    ‖fourMomentumResolvent μ a z (Vector.AwayFromOrbitComponents.of_im_ne_zero a hz)
        f‖ ≤ |z.im|⁻¹ * ‖f‖ :=
  norm_fourMomentumResolvent_apply_le (abs_pos.2 hz)
    (Vector.abs_im_le_norm_minkowskiProduct_sub a z) f

/-- Let the complex number `z` have nonzero imaginary part. Then the four-momentum operator along
the four-vector `a` minus `z` is a bijection from its domain onto the one-particle Hilbert space.
This is the criterion for a symmetric operator to be self-adjoint. -/
lemma bijective_fourMomentumOperator_sub_smul_of_im_ne_zero (a : SpaceTime 3) {z : ℂ}
    (hz : z.im ≠ 0) :
    Function.Bijective fun f : (fourMomentumOperator (E := E) μ a).domain =>
      fourMomentumOperator μ a f - z • (f : Lp E 2 μ) :=
  bijective_fourMomentumOperator_sub_smul
    (Vector.AwayFromOrbitComponents.of_im_ne_zero a hz)

/-- Let the complex number `z` have nonzero imaginary part. Take a state `f` of the domain of the
four-momentum operator along the four-vector `a`. Apply the operator to `f` and subtract `z` times
`f`. The norm of `f` is at most `|z.im|⁻¹` times the norm of the result. -/
lemma norm_le_mul_norm_fourMomentumOperator_sub_smul_of_im_ne_zero {a : SpaceTime 3} {z : ℂ}
    (hz : z.im ≠ 0) (f : (fourMomentumOperator (E := E) μ a).domain) :
    ‖(f : Lp E 2 μ)‖ ≤ |z.im|⁻¹ * ‖fourMomentumOperator μ a f - z • (f : Lp E 2 μ)‖ :=
  norm_le_mul_norm_fourMomentumOperator_sub_smul (abs_pos.2 hz)
    (Vector.abs_im_le_norm_minkowskiProduct_sub a z) f

/-!

## D. Resolvent identities

-/

/-- The first resolvent identity. Take two complex numbers `z` and `w` at positive distances from
every value `⟪k, a⟫ₘ` of the component along the four-vector `a`. The resolvent at `z` minus the
resolvent at `w`, applied to a state `f`, is `z - w` times the resolvent at `z` applied after the
resolvent at `w`. -/
lemma fourMomentumResolvent_sub_fourMomentumResolvent {a : SpaceTime 3} {z w : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) (hw : Vector.AwayFromOrbitComponents q a w)
    (f : Lp E 2 μ) :
    fourMomentumResolvent μ a z hz f - fourMomentumResolvent μ a w hw f =
      (z - w) • fourMomentumResolvent μ a z hz (fourMomentumResolvent μ a w hw f) := by
  obtain ⟨δ, hδ, h⟩ := hz
  obtain ⟨δ', hδ', h'⟩ := hw
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (fourMomentumResolvent μ a z ⟨δ, hδ, h⟩ f)
      (fourMomentumResolvent μ a w ⟨δ', hδ', h'⟩ f),
    Lp.coeFn_smul (z - w) (fourMomentumResolvent μ a z ⟨δ, hδ, h⟩
      (fourMomentumResolvent μ a w ⟨δ', hδ', h'⟩ f)),
    coeFn_fourMomentumResolvent ⟨δ, hδ, h⟩ (fourMomentumResolvent μ a w ⟨δ', hδ', h'⟩ f),
    coeFn_fourMomentumResolvent ⟨δ, hδ, h⟩ f, coeFn_fourMomentumResolvent ⟨δ', hδ', h'⟩ f]
    with k h1 h2 h3 h4 h5
  have hz : (⟪(k : Vector 3), a⟫ₘ : ℂ) - z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h k))
  have hw : (⟪(k : Vector 3), a⟫ₘ : ℂ) - w ≠ 0 := norm_pos_iff.1 (hδ'.trans_le (h' k))
  have key : ((⟪(k : Vector 3), a⟫ₘ : ℂ) - z)⁻¹ - ((⟪(k : Vector 3), a⟫ₘ : ℂ) - w)⁻¹ =
      (z - w) * ((⟪(k : Vector 3), a⟫ₘ : ℂ) - z)⁻¹ * ((⟪(k : Vector 3), a⟫ₘ : ℂ) - w)⁻¹ := by
    field_simp
    ring
  rw [h1, Pi.sub_apply, h4, h5, h2, Pi.smul_apply, h3, h5, ← sub_smul, key, smul_smul, smul_smul]

/-- Resolvents of the four-momentum operators commute. Take the resolvent along the four-vector
`a` at `z` and the resolvent along the four-vector `b` at `w`. Applied to a state `f` in either
order, they give the same state. -/
lemma fourMomentumResolvent_fourMomentumResolvent_comm {a b : SpaceTime 3} {z w : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) (hw : Vector.AwayFromOrbitComponents q b w)
    (f : Lp E 2 μ) :
    fourMomentumResolvent μ a z hz (fourMomentumResolvent μ b w hw f) =
      fourMomentumResolvent μ b w hw (fourMomentumResolvent μ a z hz f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumResolvent hz (fourMomentumResolvent μ b w hw f),
    coeFn_fourMomentumResolvent hw (fourMomentumResolvent μ a z hz f),
    coeFn_fourMomentumResolvent hz f, coeFn_fourMomentumResolvent hw f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

/-- The resolvent of the four-momentum operator along the four-vector `a` keeps the domain of the
four-momentum operator along the four-vector `b`. -/
lemma fourMomentumResolvent_apply_mem_domain_fourMomentumOperator {a b : SpaceTime 3} {z : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) {f : Lp E 2 μ}
    (hf : f ∈ (fourMomentumOperator μ b).domain) :
    fourMomentumResolvent μ a z hz f ∈ (fourMomentumOperator μ b).domain := by
  refine (Lp.memLp (fourMomentumResolvent μ a z hz (fourMomentumOperator μ b ⟨f, hf⟩))).ae_eq ?_
  filter_upwards [coeFn_fourMomentumResolvent hz (fourMomentumOperator μ b ⟨f, hf⟩),
    coeFn_fourMomentumOperator μ b ⟨f, hf⟩, coeFn_fourMomentumResolvent hz f] with k h1 h2 h3
  rw [h1, h2, h3, smul_comm]

/-- The resolvent along the four-vector `a` commutes with the four-momentum operator along the
four-vector `b`. Take a state `f` in the domain of the operator along `b`. The operator along `b`
applied to the resolvent of `f` is the resolvent of the operator along `b` applied to `f`. -/
lemma fourMomentumOperator_fourMomentumResolvent_comm {a b : SpaceTime 3} {z : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ)
    (hf : f ∈ (fourMomentumOperator μ b).domain) :
    fourMomentumOperator μ b
        ⟨_, fourMomentumResolvent_apply_mem_domain_fourMomentumOperator hz hf⟩ =
      fourMomentumResolvent μ a z hz (fourMomentumOperator μ b ⟨f, hf⟩) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ b
      ⟨_, fourMomentumResolvent_apply_mem_domain_fourMomentumOperator hz hf⟩,
    coeFn_fourMomentumResolvent hz (fourMomentumOperator μ b ⟨f, hf⟩),
    coeFn_fourMomentumOperator μ b ⟨f, hf⟩, coeFn_fourMomentumResolvent hz f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

/-- The adjoint of the resolvent of the four-momentum operator along the four-vector `a` at `z` is
the resolvent at the complex conjugate of `z`. -/
lemma adjoint_fourMomentumResolvent [CompleteSpace E] {a : SpaceTime 3} {z : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) :
    (fourMomentumResolvent (E := E) μ a z hz).adjoint =
      fourMomentumResolvent μ a (starRingEnd ℂ z)
        hz.conj := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourMomentumResolvent
      hz.conj f,
    coeFn_fourMomentumResolvent hz g]
    with k h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, map_inv₀, map_sub, Complex.conj_ofReal,
    Complex.conj_conj]

/-!

## E. Poincaré covariance

-/

variable (ℏ : ℝ) (L : StandardLorentzTransformation q)
  (hL : Measurable fun p => (L p).1)
  (D : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]

/-- The resolvent is covariant. Take the resolvent of the four-momentum operator along the
four-vector `a` at `z`, applied to a state `f`. Its transform by the Poincaré transformation `g` is
the resolvent along `toLorentzGroup g.lorentz • a` at `z`, applied to the transformed state. -/
lemma inducedUnitaryRepresentation_fourMomentumResolvent (g : ISL2C) {a : SpaceTime 3} {z : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ g (fourMomentumResolvent μ a z hz f) =
      fourMomentumResolvent μ (toLorentzGroup g.lorentz • a) z
        (hz.smul (toRestrictedLorentzGroup g.lorentz).2)
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f) := by
  have h := fourMomentumResolvent_fourMomentumOperator_sub_smul
    (hz.smul (Λ := toLorentzGroup g.lorentz) (toRestrictedLorentzGroup g.lorentz).2)
    ⟨_, inducedUnitaryRepresentation_mem_domain_fourMomentumOperator μ ℏ L hL D hD hD' g a
      ⟨_, fourMomentumResolvent_apply_mem_domain hz f⟩⟩
  rw [fourMomentumOperator_inducedUnitaryRepresentation, ← map_smul, ← map_sub,
    fourMomentumOperator_fourMomentumResolvent_sub_smul] at h
  exact h.symm

/-- Translations commute with the resolvent. Take the resolvent of the four-momentum operator along
the four-vector `a` at `z`, applied to a state `f`. Its translate by the four-vector `b` is the
resolvent applied to the translate of `f`. -/
lemma inducedUnitaryRepresentation_ofTranslation_fourMomentumResolvent (b : SpaceTime 3)
    {a : SpaceTime 3} {z : ℂ}
    (hz : Vector.AwayFromOrbitComponents q a z) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation b)
        (fourMomentumResolvent μ a z hz f) =
      fourMomentumResolvent μ a z hz
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation b) f) := by
  have h := fourMomentumResolvent_fourMomentumOperator_sub_smul hz
    ⟨_, inducedUnitaryRepresentation_ofTranslation_mem_domain_fourMomentumOperator
      μ ℏ L hL D hD hD' b a ⟨_, fourMomentumResolvent_apply_mem_domain hz f⟩⟩
  rw [fourMomentumOperator_inducedUnitaryRepresentation_ofTranslation, ← map_smul, ← map_sub,
    fourMomentumOperator_fourMomentumResolvent_sub_smul] at h
  exact h.symm

end Lorentz.ISL2C
