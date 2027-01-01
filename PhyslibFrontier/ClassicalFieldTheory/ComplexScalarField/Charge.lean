/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ComplexScalarField.Current
public import PhyslibFrontier.SpaceAndTime.SpaceTime.Derivatives
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
/-!

# The conserved charge of a complex scalar field

## i. Overview

The total charge of a complex scalar field at the time `t` is the integral over space of the time
component of its Noether current, `Q(t) = ∫ j⁰(t, x) dᵈx`. The units are natural. The speed of
light is one, and the time coordinate of spacetime is `t`.

For a solution of the equation of motion, the continuity equation says `∂_t j⁰ = -∑ᵢ ∂ᵢ jⁱ`. The
charge is then conserved, provided no charge escapes to spatial infinity. The conditions used here
are the following. The components of the current and the divergence terms `∂ᵢ jⁱ` are integrable
over space at each time. Near each time, the time derivative of the charge density is bounded by
one integrable function. A twice continuously differentiable field that vanishes outside a compact
region of space, at all nearby times, satisfies these conditions.

## ii. Key results

- `ComplexScalarField.charge` : the total charge at a given time.
- `ComplexScalarField.HasIntegrableCurrent` : the conditions on the current at spatial infinity.
- `ComplexScalarField.charge_eq_charge` : the total charge of a solution is the same at all times.
- `ComplexScalarField.deriv_charge_eq_zero` : the time derivative of the total charge of a solution
  vanishes.
- `ComplexScalarField.hasIntegrableCurrent_of_eq_zero_outside_compact` : fields that vanish outside
  a compact region of space satisfy the conditions.
- `ComplexScalarField.charge_phaseRotation` and `ComplexScalarField.charge_chargeConjugate` : the
  charge under the phase rotations and under charge conjugation.

## iii. Table of contents

- A. The total charge
- B. Conservation of the charge
- C. Fields that vanish outside a compact region
- D. The charge under the symmetries

## iv. References

* D. Tong, Quantum Field Theory lecture notes, sections 1.3 (Symmetries: a conserved current
  implies a conserved charge) and 1.3.4 (Internal Symmetries: the complex scalar field).
  <https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html>. [ref: tong_qft]

-/

@[expose] public section

open SpaceTime MeasureTheory Topology

namespace ComplexScalarField

variable {d : ℕ}

/-!

## A. The total charge

-/

/-- The total charge `Q(t) = ∫ j⁰ dᵈx` of a complex scalar field at the time `t`, the integral over
space of the time component of its Noether current. -/
noncomputable def charge (φ : SpaceTime d → ℂ) (t : Time) : ℝ :=
  ∫ x : Space d, current φ (Sum.inl 0) ((toTimeAndSpace 1).symm (t, x))

/-- The conditions at spatial infinity under which the total charge of a complex scalar field can
be differentiated in time and no charge escapes. -/
structure HasIntegrableCurrent (φ : SpaceTime d → ℂ) : Prop where
  /-- Each component of the Noether current of the complex scalar field is integrable over space at
  each time. -/
  integrable_current : ∀ μ t,
    Integrable fun x : Space d => current φ μ ((toTimeAndSpace 1).symm (t, x))
  /-- Each term `∂ᵢ jⁱ` of the spatial divergence of the Noether current of the complex scalar
  field is integrable over space at each time. -/
  integrable_deriv_current : ∀ (i : Fin d) t,
    Integrable fun x : Space d =>
      ∂_ (Sum.inr i) (current φ (Sum.inr i)) ((toTimeAndSpace 1).symm (t, x))
  /-- Near each time, the time derivative of the charge density `j⁰` of the complex scalar field is
  bounded by one integrable function of the position. -/
  exists_bound_deriv_time_current : ∀ t₀ : Time, ∃ bound : Space d → ℝ, Integrable bound ∧
    ∀ᶠ t in 𝓝 t₀, ∀ x,
      ‖∂_ (Sum.inl 0) (current φ (Sum.inl 0)) ((toTimeAndSpace 1).symm (t, x))‖ ≤ bound x

/-!

## B. Conservation of the charge

-/

/-- The integral over all space of each term `∂ᵢ jⁱ` of the divergence of the Noether current of a
complex scalar field vanishes. -/
lemma integral_deriv_space_current_eq_zero {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ)
    (h : HasIntegrableCurrent φ) (i : Fin d) (t : Time) :
    ∫ x : Space d, ∂_ (Sum.inr i) (current φ (Sum.inr i)) ((toTimeAndSpace 1).symm (t, x)) =
      0 := by
  have hj : Differentiable ℝ (current φ (Sum.inr i)) :=
    (contDiff_current hφ _).differentiable one_ne_zero
  have hslice : Differentiable ℝ
      fun x : Space d => current φ (Sum.inr i) ((toTimeAndSpace 1).symm (t, x)) :=
    hj.comp ((toTimeAndSpace 1).symm.differentiable.comp
      ((differentiable_const t).prodMk differentiable_id))
  have hderiv (x : Space d) :
      ∂_ (Sum.inr i) (current φ (Sum.inr i)) ((toTimeAndSpace 1).symm (t, x)) =
        fderiv ℝ (fun y : Space d => current φ (Sum.inr i) ((toTimeAndSpace 1).symm (t, y))) x
          (Space.basis i) := by
    rw [deriv_sum_inr 1 _ hj, ContinuousLinearEquiv.apply_symm_apply, Space.deriv_eq]
  have hint := h.integrable_deriv_current i t
  simp only [hderiv] at hint ⊢
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space d => (1 : ℝ))
    (g := fun x : Space d => current φ (Sum.inr i) ((toTimeAndSpace 1).symm (t, x)))
    (v := Space.basis i) (by simp) (by simpa using hint)
    (by simpa using h.integrable_current (Sum.inr i) t)
    (fun _ _ => differentiableAt_const _) (fun x _ => hslice x)
  simpa using hparts

/-- The total charge of a solution of the equation of motion of a complex scalar field, with no
charge escaping to spatial infinity, has vanishing time derivative. -/
lemma hasDerivAt_charge {S : ComplexScalarField} {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ)
    (heom : S.EquationOfMotion φ) (h : HasIntegrableCurrent φ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => charge φ (Time.toRealCLE.symm r)) 0 s := by
  have hj : Differentiable ℝ (current φ (Sum.inl 0)) :=
    (contDiff_current hφ _).differentiable one_ne_zero
  have hflux (x : Space d) :
      ∂_ (Sum.inl 0) (current φ (Sum.inl 0))
          ((toTimeAndSpace 1).symm (Time.toRealCLE.symm s, x)) =
        -∑ i : Fin d, ∂_ (Sum.inr i) (current φ (Sum.inr i))
          ((toTimeAndSpace 1).symm (Time.toRealCLE.symm s, x)) :=
    deriv_time_current_eq_neg_sum_deriv_space_current hφ heom _
  have hzero : ∫ x : Space d, ∂_ (Sum.inl 0) (current φ (Sum.inl 0))
      ((toTimeAndSpace 1).symm (Time.toRealCLE.symm s, x)) = 0 := by
    simp only [hflux]
    rw [integral_neg, integral_finsetSum _ fun i _ => h.integrable_deriv_current i _]
    simp [integral_deriv_space_current_eq_zero hφ h]
  obtain ⟨bound, hbound, hle⟩ := h.exists_bound_deriv_time_current (Time.toRealCLE.symm s)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (F := fun r (x : Space d) => current φ (Sum.inl 0)
      ((toTimeAndSpace 1).symm (Time.toRealCLE.symm r, x)))
    (F' := fun r (x : Space d) => ∂_ (Sum.inl 0) (current φ (Sum.inl 0))
      ((toTimeAndSpace 1).symm (Time.toRealCLE.symm r, x)))
    (Time.toRealCLE.symm.continuous.continuousAt.preimage_mem_nhds hle)
    (.of_forall fun r => (h.integrable_current _ _).aestronglyMeasurable)
    (h.integrable_current _ _)
    (by
      simp only [hflux]
      exact (integrable_finsetSum _ fun i _ =>
        h.integrable_deriv_current i _).neg.aestronglyMeasurable)
    (.of_forall fun x r hr => hr x) hbound
    (.of_forall fun x r _ => by simpa using hasDerivAt_comp_toTimeAndSpace_symm 1 hj x r)
  rw [← hzero]
  exact hmain.2

/-- The total charge of a solution of the equation of motion of a complex scalar field, with no
charge escaping to spatial infinity, is the same at all times. -/
lemma charge_eq_charge {S : ComplexScalarField} {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ)
    (heom : S.EquationOfMotion φ) (h : HasIntegrableCurrent φ) (t₁ t₂ : Time) :
    charge φ t₁ = charge φ t₂ := by
  have := is_const_of_deriv_eq_zero
    (fun s => (hasDerivAt_charge hφ heom h s).differentiableAt)
    (fun s => (hasDerivAt_charge hφ heom h s).deriv)
    (Time.toRealCLE t₁) (Time.toRealCLE t₂)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using this

/-- The total charge of a solution of the equation of motion of a complex scalar field, with no
charge escaping to spatial infinity, is conserved. -/
lemma deriv_charge_eq_zero {S : ComplexScalarField} {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ)
    (heom : S.EquationOfMotion φ) (h : HasIntegrableCurrent φ) (t : Time) :
    Time.deriv (charge φ) t = 0 := by
  have hconst : charge φ = fun _ => charge φ t :=
    funext fun s => charge_eq_charge hφ heom h s t
  rw [Time.deriv_eq, hconst, fderiv_fun_const]
  rfl

/-!

## C. Fields that vanish outside a compact region

-/

/-- A complex scalar field that, near each time, vanishes outside a compact region of space
satisfies the conditions at spatial infinity for charge conservation. -/
lemma hasIntegrableCurrent_of_eq_zero_outside_compact {φ : SpaceTime d → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ t₀ : Time, ∃ K : Set (Space d), IsCompact K ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, φ ((toTimeAndSpace 1).symm (t, x)) = 0) :
    HasIntegrableCurrent φ := by
  have hsymm : Continuous fun p : Time × Space d => (toTimeAndSpace (d := d) 1).symm p :=
    (toTimeAndSpace 1).symm.continuous
  have hslice (t : Time) : Continuous fun x : Space d => (toTimeAndSpace 1).symm (t, x) :=
    hsymm.comp (Continuous.prodMk_right t)
  have hcont (μ ν : Fin 1 ⊕ Fin d) : Continuous (∂_ ν (current φ μ)) :=
    ((contDiff_current hφ μ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvanish (t₀ : Time) : ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K,
      ∀ μ ν, current φ μ ((toTimeAndSpace 1).symm (t, x)) = 0 ∧
        ∂_ ν (current φ μ) ((toTimeAndSpace 1).symm (t, x)) = 0 := by
    obtain ⟨K, hKc, hK0⟩ := hK t₀
    refine ⟨K, hKc, hK0.eventually_nhds.mono fun t ht x hx μ ν => ?_⟩
    have htend : Filter.Tendsto (toTimeAndSpace (d := d) 1)
        (𝓝 ((toTimeAndSpace 1).symm (t, x))) (𝓝 t ×ˢ 𝓝 x) := by
      rw [← nhds_prod_eq]
      exact (toTimeAndSpace 1).continuous.tendsto' _ _ ((toTimeAndSpace 1).apply_symm_apply _)
    refine current_and_deriv_eq_zero_of_eventuallyEq_zero ?_ μ ν
    filter_upwards [htend.eventually (ht.prod_mk (hKc.isClosed.isOpen_compl.mem_nhds hx))]
      with y hy
    have hy0 := hy.1 _ hy.2
    rwa [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at hy0
  refine ⟨fun μ t => ?_, fun i t => ?_, fun t₀ => ?_⟩
  · obtain ⟨K, hKc, h0⟩ := hvanish t
    exact ((contDiff_current hφ μ).continuous.comp (hslice t)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun x hx => (h0.self_of_nhds x hx μ μ).1)
  · obtain ⟨K, hKc, h0⟩ := hvanish t
    exact ((hcont _ _).comp (hslice t)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun x hx => (h0.self_of_nhds x hx _ _).2)
  · obtain ⟨K, hKc, h0⟩ := hvanish t₀
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h0
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ r).prod hKc).exists_bound_of_continuousOn
      ((hcont (Sum.inl 0) (Sum.inl 0)).comp hsymm).continuousOn
    refine ⟨K.indicator fun _ => C, (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator
      hKc.measurableSet, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds t₀ hr] with t ht x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hC (t, x) ⟨ht, hx⟩
    · rw [Set.indicator_of_notMem hx, (hball ht x hx (Sum.inl 0) (Sum.inl 0)).2, norm_zero]

/-!

## D. The charge under the symmetries

-/

/-- The total charge of a complex scalar field is unchanged by a global phase rotation. -/
lemma charge_phaseRotation (α : ℝ) {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ) :
    charge (phaseRotation α φ) = charge φ := by
  funext t
  simp only [charge, current_phaseRotation α hφ]

/-- The charge conjugate of a complex scalar field has the opposite total charge. -/
lemma charge_chargeConjugate {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ) :
    charge (chargeConjugate φ) = -charge φ := by
  funext t
  simp only [charge, current_chargeConjugate hφ, Pi.neg_apply, integral_neg]

end ComplexScalarField
