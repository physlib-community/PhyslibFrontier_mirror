/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import PhyslibFrontier.SpaceAndTime.SpaceTime.Derivatives
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
/-!

# The d'Alembertian on spacetime

## i. Overview

The d'Alembertian, or wave operator, is the differential operator of relativistic wave equations.
Physlib's Minkowski metric is mostly minus. So the d'Alembertian is the sum over the coordinates
`μ` of `minkowskiMatrix μ μ` times the second derivative along `μ`. The time coordinate is the
speed of light times the time. So the d'Alembertian is the second time derivative divided by the
square of the speed of light, minus the Laplacian.

A free scalar field of definite mass obeys the Klein–Gordon equation. Take the mass times
the speed of light, divided by the reduced Planck constant. The equation says that the
d'Alembertian of the field is minus the square of this number times the field.

In this module we define the d'Alembertian of a field with values in any real normed vector
space. We
prove that it is linear on twice continuously differentiable fields. So superpositions of
solutions of the Klein–Gordon equation with the same mass are again solutions.

The d'Alembertian is invariant under translations, since derivatives do not change when a field
is shifted. It is also invariant under Lorentz transformations, since they preserve the Minkowski
metric. So a solution of the Klein–Gordon equation
composed with a Lorentz transformation is again a solution, with the same mass.

The d'Alembertian also appears in the field equations of a vector field, such as the
electromagnetic four-potential or the Proca field of a massive spin-one particle. Take a
four-potential given by its components. The divergence of its field strength is the d'Alembertian
of the potential, minus the gradient of the divergence of the potential. The divergence of this
divergence vanishes identically, since derivatives commute.

## ii. Key results

- `SpaceTime.dAlembertian` : the d'Alembertian of a field on spacetime.
- `SpaceTime.dAlembertian_const_smul` : the d'Alembertian commutes with constant factors.
- `SpaceTime.dAlembertian_finset_sum` : the d'Alembertian of a finite sum of fields is the sum of
  their d'Alembertians.
- `SpaceTime.dAlembertian_sub` : the d'Alembertian of a difference of fields is the difference of
  their d'Alembertians.
- `SpaceTime.dAlembertian_comp_sub`, `SpaceTime.dAlembertian_comp_add` : the d'Alembertian is
  invariant under translations.
- `SpaceTime.dAlembertian_comp_lorentz_action` : the d'Alembertian is invariant under Lorentz
  transformations.
- `SpaceTime.dAlembertian_comp_lorentz_action_eq_smul` : the Klein–Gordon equation is Lorentz
  invariant.
- `SpaceTime.sum_deriv_smul_deriv_sub_smul_deriv` : the divergence of the field strength of a
  four-potential, in terms of its d'Alembertian and its divergence.
- `SpaceTime.sum_deriv_sum_deriv_smul_deriv_sub_smul_deriv_eq_zero` : the divergence of the
  divergence of the field strength vanishes.

## iii. Table of contents

- A. The d'Alembertian
- B. Linearity
- C. Poincaré invariance
- D. The divergence of a field strength
- E. Static fields

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the Klein–Gordon equation for the Fourier transform of a wave function
  on a mass shell. Their metric is mostly plus, so their wave operator `□` is minus the
  d'Alembertian here.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 2.2, the Klein–Gordon
  equation with the mostly minus metric. [ref: peskin_schroeder_qft]
* Wikipedia, D'Alembert operator, introduction, the Lorentz invariance of the d'Alembertian.
  <https://en.wikipedia.org/wiki/D%27Alembert_operator>. [ref: wikipedia_dalembert_operator]
* Wikipedia, Proca action, section "Equation". The divergence of the field strength of a
  four-potential is its d'Alembertian minus the gradient of its divergence.
  <https://en.wikipedia.org/wiki/Proca_action#Equation>. [ref: wikipedia_proca_action]

-/

@[expose] public section

namespace SpaceTime

variable {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-!

## A. The d'Alembertian

-/

/-- The d'Alembertian, or wave operator, of a field on spacetime. It is the sum over the
coordinates `μ` of `minkowskiMatrix μ μ` times the second derivative along `μ`. This is the
second time derivative divided by the square of the speed of light, minus the Laplacian. -/
noncomputable def dAlembertian (f : SpaceTime d → M) : SpaceTime d → M :=
  ∑ μ, minkowskiMatrix μ μ • ∂_ μ (∂_ μ f)

/-- The d'Alembertian of a field at an event, as the sum over the coordinates `μ` of
`minkowskiMatrix μ μ` times the second derivative along `μ`. -/
lemma dAlembertian_apply (f : SpaceTime d → M) (x : SpaceTime d) :
    dAlembertian f x = ∑ μ, minkowskiMatrix μ μ • ∂_ μ (∂_ μ f) x := by
  simp only [dAlembertian, Finset.sum_apply, Pi.smul_apply]

/-!

## B. Linearity

-/

/-- The d'Alembertian of a twice continuously differentiable field times a constant is the
constant times its d'Alembertian. -/
lemma dAlembertian_const_smul {R : Type} [Semiring R] [Module R M] [SMulCommClass ℝ R M]
    [ContinuousConstSMul R M] (a : R) {f : SpaceTime d → M} (hf : ContDiff ℝ 2 f) :
    dAlembertian (a • f) = a • dAlembertian f := by
  simp only [dAlembertian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_const_smul μ a (hf.differentiable (by norm_num)),
    deriv_const_smul μ a (differentiable_deriv μ f hf), smul_comm]

/-- The d'Alembertian of a finite sum of twice continuously differentiable fields is the sum of
their d'Alembertians. -/
lemma dAlembertian_finset_sum {ι : Type} (s : Finset ι) {f : ι → SpaceTime d → M}
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) :
    dAlembertian (∑ i ∈ s, f i) = ∑ i ∈ s, dAlembertian (f i) := by
  simp only [dAlembertian]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_finset_sum μ s fun i hi => (hf i hi).differentiable (by norm_num),
    deriv_finset_sum μ s fun i hi => differentiable_deriv μ (f i) (hf i hi), Finset.smul_sum]

/-- The d'Alembertian of the difference of two fields is the difference of their
d'Alembertians. -/
lemma dAlembertian_sub {f g : SpaceTime d → M} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dAlembertian (f - g) = dAlembertian f - dAlembertian g := by
  have h := dAlembertian_finset_sum Finset.univ (f := ![f, (-1 : ℝ) • g])
    fun i _ => by fin_cases i; exacts [hf, hg.const_smul (-1 : ℝ)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, h, dAlembertian_const_smul _ hg, neg_one_smul,
    ← sub_eq_add_neg]

/-- The d'Alembertian of a twice continuously differentiable field followed by a continuous linear
map `T` is the d'Alembertian of the field followed by `T`. For example, the real part of a
complex field has the real part of its d'Alembertian. -/
lemma dAlembertian_clm_comp {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (T : M →L[ℝ] N)
    {f : SpaceTime d → M} (hf : ContDiff ℝ 2 f) :
    dAlembertian (T ∘ f) = T ∘ dAlembertian f := by
  funext x
  simp only [dAlembertian_apply, Function.comp_apply,
    deriv_clm_comp _ T (hf.differentiable (by norm_num)),
    deriv_clm_comp _ T (differentiable_deriv _ f hf), map_sum, map_smul]

/-!

## C. Poincaré invariance

-/

/-- The d'Alembertian is invariant under spacetime translations. Shifting a field by the event
`a` shifts its d'Alembertian by `a`. -/
lemma dAlembertian_comp_sub (f : SpaceTime d → M) (a : SpaceTime d) :
    dAlembertian (fun x => f (x - a)) = fun x => dAlembertian f (x - a) := by
  funext x
  simp only [dAlembertian_apply, deriv_comp_sub]

/-- The d'Alembertian of a field composed with the translation of spacetime by the four-vector
`a` is the d'Alembertian of the field at the translated event. -/
lemma dAlembertian_comp_add (f : SpaceTime d → M) (a : SpaceTime d) :
    dAlembertian (fun x => f (x + a)) = fun x => dAlembertian f (x + a) := by
  simpa only [sub_neg_eq_add] using dAlembertian_comp_sub f (-a)

/-- The d'Alembertian is invariant under Lorentz transformations. Take a twice continuously
differentiable field and a Lorentz transformation `Λ`. At an event `x`, the d'Alembertian of the
field composed with `Λ` is the d'Alembertian of the field at the transformed event `Λ • x`. The
proof uses that `Λ` preserves the Minkowski metric, in the form
`LorentzGroup.sum_minkowskiMatrix_mul_mul_eq`. -/
lemma dAlembertian_comp_lorentz_action {f : SpaceTime d → M} (hf : ContDiff ℝ 2 f)
    (Λ : LorentzGroup d) (x : SpaceTime d) :
    dAlembertian (fun y => f (Λ • y)) x = dAlembertian f (Λ • x) := by
  rw [dAlembertian_apply, dAlembertian_apply]
  simp only [deriv_deriv_comp_lorentz_action _ hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, LorentzGroup.sum_minkowskiMatrix_mul_mul_eq]
  rw [Finset.sum_eq_single ν (fun ρ _ h => by rw [minkowskiMatrix.off_diag_zero (Ne.symm h),
    zero_smul]) (by simp)]

/-- A twice continuously differentiable field whose d'Alembertian is the constant `a` times the
field, such as a solution of the Klein–Gordon equation, gives another such field when composed
with a Lorentz transformation `Λ`. So the Klein–Gordon equation is Lorentz invariant. -/
lemma dAlembertian_comp_lorentz_action_eq_smul {f : SpaceTime d → M} (hf : ContDiff ℝ 2 f)
    {a : ℝ} (h : dAlembertian f = a • f) (Λ : LorentzGroup d) :
    dAlembertian (fun y => f (Λ • y)) = a • fun y => f (Λ • y) := by
  funext x
  rw [dAlembertian_comp_lorentz_action hf Λ x, h]
  rfl

/-!

## D. The divergence of a field strength

-/

/-- The derivative along the coordinate `μ` of the d'Alembertian of a three times continuously
differentiable field is the d'Alembertian of its derivative along `μ`. -/
lemma deriv_dAlembertian (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → M} (hf : ContDiff ℝ 3 f) :
    ∂_ μ (dAlembertian f) = dAlembertian (∂_ μ f) := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd (ν : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (∂_ ν f) := contDiff_deriv ν f (n := 2) hf
  simp only [dAlembertian]
  rw [deriv_finset_sum μ _ fun ν _ =>
    (differentiable_deriv ν (∂_ ν f) (hd ν)).const_smul (minkowskiMatrix ν ν)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [deriv_const_smul μ _ (differentiable_deriv ν (∂_ ν f) (hd ν)),
    deriv_commute μ ν (∂_ ν f) (hd ν), deriv_commute μ ν f h2]

/-- The divergence of the field strength of a four-potential. The potential is given by its
twice continuously differentiable components `A μ`, for each spacetime index `μ`. Its field strength
has components `minkowskiMatrix μ μ • ∂_ μ (A ν) - minkowskiMatrix ν ν • ∂_ ν (A μ)`. Their sum of
derivatives along `μ` is the d'Alembertian of `A ν`, minus `minkowskiMatrix ν ν` times the
derivative along `ν` of the divergence `∑ μ, ∂_ μ (A μ)` of the potential. -/
lemma sum_deriv_smul_deriv_sub_smul_deriv {A : Fin 1 ⊕ Fin d → SpaceTime d → M}
    (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (ν : Fin 1 ⊕ Fin d) :
    ∑ μ, ∂_ μ (minkowskiMatrix μ μ • ∂_ μ (A ν) - minkowskiMatrix ν ν • ∂_ ν (A μ)) =
      dAlembertian (A ν) - minkowskiMatrix ν ν • ∂_ ν (∑ μ, ∂_ μ (A μ)) := by
  have hd (μ σ : Fin 1 ⊕ Fin d) : Differentiable ℝ (∂_ σ (A μ)) :=
    differentiable_deriv σ (A μ) (hA μ)
  have hterm (μ : Fin 1 ⊕ Fin d) :
      ∂_ μ (minkowskiMatrix μ μ • ∂_ μ (A ν) - minkowskiMatrix ν ν • ∂_ ν (A μ)) =
        minkowskiMatrix μ μ • ∂_ μ (∂_ μ (A ν)) -
          minkowskiMatrix ν ν • ∂_ ν (∂_ μ (A μ)) := by
    rw [sub_eq_add_neg, ← neg_smul, deriv_add μ _ _ ((hd ν μ).const_smul _)
      ((hd μ ν).const_smul _), deriv_const_smul μ _ (hd ν μ), deriv_const_smul μ _ (hd μ ν),
      deriv_commute μ ν (A μ) (hA μ), neg_smul, ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun μ _ => hterm μ, Finset.sum_sub_distrib,
    deriv_finset_sum ν _ fun μ _ => hd μ μ, Finset.smul_sum]
  rfl

/-- The divergence of the divergence of the field strength of a four-potential vanishes. The
potential is given by its three times continuously differentiable components `A μ`, for each
spacetime index `μ`. Its field strength has components
`minkowskiMatrix μ μ • ∂_ μ (A ν) - minkowskiMatrix ν ν • ∂_ ν (A μ)`. This is why a source of
the field strength must be a conserved current. -/
lemma sum_deriv_sum_deriv_smul_deriv_sub_smul_deriv_eq_zero
    {A : Fin 1 ⊕ Fin d → SpaceTime d → M} (hA : ∀ μ, ContDiff ℝ 3 (A μ)) :
    ∑ ν, ∂_ ν (∑ μ, ∂_ μ (minkowskiMatrix μ μ • ∂_ μ (A ν) -
      minkowskiMatrix ν ν • ∂_ ν (A μ))) = 0 := by
  have hA2 (μ : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (A μ) := (hA μ).of_le (by norm_num)
  have hdA (μ σ : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (∂_ σ (A μ)) :=
    contDiff_deriv σ (A μ) (n := 2) (hA μ)
  have hD : ContDiff ℝ 2 (∑ μ, ∂_ μ (A μ)) := by
    rw [show (∑ μ, ∂_ μ (A μ)) = fun x => ∑ μ, ∂_ μ (A μ) x from
      funext fun x => Finset.sum_apply _ _ _]
    exact ContDiff.sum fun μ _ => hdA μ μ
  have hbox (ν : Fin 1 ⊕ Fin d) : Differentiable ℝ (dAlembertian (A ν)) := by
    simp only [dAlembertian]
    exact Differentiable.sum fun μ _ => ((contDiff_deriv μ (∂_ μ (A ν)) (n := 1)
      (hdA ν μ)).differentiable one_ne_zero).const_smul _
  have hdD (ν : Fin 1 ⊕ Fin d) : Differentiable ℝ (∂_ ν (∑ μ, ∂_ μ (A μ))) :=
    differentiable_deriv ν _ hD
  simp only [sum_deriv_smul_deriv_sub_smul_deriv hA2]
  calc _ = ∑ ν, (dAlembertian (∂_ ν (A ν)) -
        minkowskiMatrix ν ν • ∂_ ν (∂_ ν (∑ μ, ∂_ μ (A μ)))) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [sub_eq_add_neg, ← neg_smul, deriv_add ν _ _ (hbox ν) ((hdD ν).const_smul _),
          deriv_const_smul ν _ (hdD ν), deriv_dAlembertian ν (hA ν), neg_smul,
          ← sub_eq_add_neg]
    _ = 0 := by
        rw [Finset.sum_sub_distrib, ← dAlembertian_finset_sum _ fun ν _ => hdA ν ν, sub_eq_zero]
        rfl

/-!

## E. Static fields

-/

open Space in
/-- The d'Alembertian of a static real scalar field is minus its Laplacian. -/
lemma dAlembertian_comp_space {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) :
    dAlembertian (fun x : SpaceTime d => f x.space) = fun x => -Δ f x.space := by
  have hd := hf.differentiable two_ne_zero
  funext x
  simp only [dAlembertian_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    deriv_inl_comp_space hd, deriv_inr_comp_space hd,
    deriv_inr_comp_space (Space.deriv_differentiable hf _), laplacian_eq_sum_snd_deriv]
  simp

open Space in
/-- The d'Alembertian of a constant multiple of a static real scalar field is minus the same
multiple of its Laplacian. -/
lemma dAlembertian_const_mul_comp_space (a : ℝ) {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) :
    dAlembertian (fun x : SpaceTime d => a * f x.space) = fun x => -(a * Δ f x.space) := by
  rw [show (fun x : SpaceTime d => a * f x.space) = a • fun x : SpaceTime d => f x.space from rfl,
    dAlembertian_const_smul a (hf.fun_comp space.contDiff), dAlembertian_comp_space hf]
  funext x
  simp

end SpaceTime
