/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Electromagnetism.Kinematics.EMPotential
public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian
/-!

# The field strength of an electromagnetic potential

## i. Overview

The field strength of an electromagnetic potential is `ElectromagneticPotential.toFieldStrength`
in Physlib. This module adds four kinds of results about it.

A field strength is determined by its components `F^{μν}`. So two field strengths can be compared
component by component.

The field strength is linear in the potential. Physlib shows this for the sum of two potentials,
and here it is extended to finite superpositions, such as sums of plane waves.

The divergence of the field strength is the d'Alembertian of the potential minus the gradient of
the divergence of the potential. This gives the Proca equation, the field equation of a massive
vector field. It says that the divergence of the field strength is `-κ ^ 2` times the potential.
Here `κ` is the mass times the speed of light divided by the reduced Planck constant. For nonzero
`κ` the Proca equation holds exactly when two simpler equations hold. Each component of the
potential solves the Klein–Gordon equation with the same `κ`. The potential also satisfies the
Lorenz condition, so its divergence vanishes. The Lorenz condition follows from the Proca
equation, because the divergence of the divergence of the field strength vanishes.

A solution of the Proca equation with nonzero `κ` is determined by its field strength. The
equation gives the potential as a multiple of the divergence of the field strength. If each
component of a potential solves the Klein–Gordon equation, so does each component of its field
strength.

Shifting a potential in spacetime shifts its field strength in the same way.

## ii. Key results

- `ElectromagneticPotential.toFieldStrength_apply_eq_iff` : two field strengths are equal exactly
  when all their components are.
- `ElectromagneticPotential.toFieldStrength_apply_eq_zero_iff` : a field strength vanishes exactly
  when all its components do.
- `ElectromagneticPotential.toFieldStrength_zero` : the zero potential has zero field strength.
- `ElectromagneticPotential.toFieldStrength_sum` : the field strength of a finite superposition of
  differentiable potentials is the sum of their field strengths.
- `ElectromagneticPotential.toFieldStrength_eval_sum` : the same for each component of the field
  strength.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval` : the divergence of the field strength.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval_eq_neg_sq_mul` : the Klein–Gordon
  equation and the Lorenz condition give the Proca equation.
- `ElectromagneticPotential.forall_sum_deriv_toFieldStrength_eval_eq_iff` : for nonzero mass the
  Proca equation is equivalent to the Klein–Gordon equation and the Lorenz condition.
- `ElectromagneticPotential.eq_of_toFieldStrength_eq_of_sum_deriv_toFieldStrength_eval_eq` :
  for nonzero mass a solution of the Proca equation is determined by its field strength.
- `ElectromagneticPotential.dAlembertian_toFieldStrength_eval` : the field strength of a solution
  of the Klein–Gordon equation solves it too.
- `ElectromagneticPotential.toFieldStrength_comp_sub` : the field strength of a translated
  potential is the translated field strength.

## iii. Table of contents

- A. The components of the field strength
- B. Finite superpositions
- C. The divergence of the field strength and the Proca equation
- D. Translations

## iv. References

* Wikipedia, Electromagnetic tensor, section Definition, the field strength as the
  antisymmetrized derivative of the four-potential, linear in the potential.
  <https://en.wikipedia.org/wiki/Electromagnetic_tensor#Definition>.
  [ref: wikipedia_electromagnetic_tensor]
* Wikipedia, Proca action, section "Equation". The Proca equation, and its split into the Lorenz
  condition and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Proca_action#Equation>. [ref: wikipedia_proca_action]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The components of the field strength

-/

open TensorSpecies Tensor in
/-- The field strength of an electromagnetic potential `A` at the event `x` equals that of a
potential `B` at the event `y` exactly when all their components are equal. -/
lemma toFieldStrength_apply_eq_iff {A B : ElectromagneticPotential d} {x y : SpaceTime d} :
    A.toFieldStrength x = B.toFieldStrength y ↔
      ∀ μ ν, toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ =
        toScalar {B.toFieldStrength y | [μ] [ν]}ᵀ := by
  refine ⟨fun h _ _ => by rw [h], fun h => ?_⟩
  rw [toFieldStrength_eq_sum_basis_eval (A := A), toFieldStrength_eq_sum_basis_eval (A := B)]
  simp only [h]

open TensorSpecies Tensor in
/-- The field strength of an electromagnetic potential `A` vanishes at the event `x` exactly when
all its components vanish there. -/
lemma toFieldStrength_apply_eq_zero_iff {A : ElectromagneticPotential d} {x : SpaceTime d} :
    A.toFieldStrength x = 0 ↔ ∀ μ ν, toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ = 0 := by
  refine ⟨fun h _ _ => by simp only [h, map_zero], fun h => ?_⟩
  rw [toFieldStrength_eq_sum_basis_eval]
  simp only [h, zero_smul, Finset.sum_const_zero]

/-!

## B. Finite superpositions

-/

/-- The zero potential has zero field strength at every event `x`. -/
lemma toFieldStrength_zero (x : SpaceTime d) :
    (0 : ElectromagneticPotential d).toFieldStrength x = 0 := by
  have h := toFieldStrength_add (0 : ElectromagneticPotential d) 0 x (differentiable_const 0)
    (differentiable_const 0)
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The field strength of a finite superposition of differentiable potentials `A i`, for `i` in
`s`, is the sum of their field strengths, at every event `x`. -/
lemma toFieldStrength_sum {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d)
    (hA : ∀ i ∈ s, Differentiable ℝ (A i)) (x : SpaceTime d) :
    (∑ i ∈ s, A i).toFieldStrength x = ∑ i ∈ s, (A i).toFieldStrength x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact toFieldStrength_zero x
  | insert i s hi ih =>
    have hs : Differentiable ℝ (∑ j ∈ s, A j : ElectromagneticPotential d) := by
      have h : ((∑ j ∈ s, A j : ElectromagneticPotential d) : SpaceTime d → Lorentz.Vector d) =
          fun y => ∑ j ∈ s, A j y :=
        funext fun y => sum_apply s A y
      rw [h]
      exact Differentiable.fun_sum fun j hj => hA j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      toFieldStrength_add _ _ x (hA i (Finset.mem_insert_self i s)) hs,
      ih fun j hj => hA j (Finset.mem_insert_of_mem hj)]

open TensorSpecies Tensor in
/-- Each component of the field strength of a finite superposition of differentiable potentials is
the sum of the components of their field strengths. -/
lemma toFieldStrength_eval_sum {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d)
    (hA : ∀ i ∈ s, Differentiable ℝ (A i)) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    toScalar {(∑ i ∈ s, A i).toFieldStrength x | [μ] [ν]}ᵀ =
      ∑ i ∈ s, toScalar {(A i).toFieldStrength x | [μ] [ν]}ᵀ := by
  rw [toFieldStrength_sum s A hA x]
  simp only [map_sum]

/-!

## C. The divergence of the field strength and the Proca equation

-/

open SpaceTime

open TensorSpecies Tensor in
/-- Each component `μ ν` of the field strength of a differentiable potential `A`, as a field on
spacetime, is `minkowskiMatrix μ μ` times the derivative along `μ` of the component `ν` of the
potential, minus `minkowskiMatrix ν ν` times the derivative along `ν` of its component `μ`. -/
lemma toFieldStrength_eval_eq_smul_deriv_sub_smul_deriv {A : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (μ ν : Fin 1 ⊕ Fin d) :
    (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) =
      minkowskiMatrix μ μ • ∂_ μ (fun x => A x ν) -
        minkowskiMatrix ν ν • ∂_ ν (fun x => A x μ) := by
  funext x
  rw [toFieldStrength_eval_apply_eq_single, deriv_apply_eq μ ν A hA,
    deriv_apply_eq ν μ A hA]
  rfl

open TensorSpecies Tensor in
/-- The divergence of the field strength of a twice continuously differentiable potential `A` is
the d'Alembertian of its component `ν` minus `minkowskiMatrix ν ν` times the derivative along `ν`
of the divergence of `A`. Here `ν` is a spacetime index. -/
lemma sum_deriv_toFieldStrength_eval {A : ElectromagneticPotential d} (hA : ContDiff ℝ 2 A)
    (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    ∑ μ, ∂_ μ (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) x =
      dAlembertian (fun y => A y ν) x -
        minkowskiMatrix ν ν * ∂_ ν (∑ μ, ∂_ μ (fun y => A y μ)) x := by
  simp only [toFieldStrength_eval_eq_smul_deriv_sub_smul_deriv
    (hA.differentiable (by norm_num))]
  rw [← Finset.sum_apply, sum_deriv_smul_deriv_sub_smul_deriv
    (fun μ => (contDiff_vector A).2 hA μ) ν]
  rfl

open TensorSpecies Tensor in
/-- A twice continuously differentiable potential `A` whose components solve the Klein–Gordon
equation and which satisfies the Lorenz condition solves the Proca equation. The Klein–Gordon
equation says that the d'Alembertian of each component is `-κ ^ 2` times the component. Here `κ`
is a real number, the mass times the speed of light divided by the reduced Planck constant. The
Lorenz condition says that the divergence of the potential vanishes. The Proca equation says that
the divergence of the field strength is `-κ ^ 2` times the potential. -/
lemma sum_deriv_toFieldStrength_eval_eq_neg_sq_mul {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ 2 A) {κ : ℝ}
    (hbox : ∀ ν, dAlembertian (fun y => A y ν) = (-κ ^ 2) • fun y => A y ν)
    (hlor : ∑ μ, ∂_ μ (fun y => A y μ) = 0) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    ∑ μ, ∂_ μ (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) x = -κ ^ 2 * A x ν := by
  rw [sum_deriv_toFieldStrength_eval hA, hbox, hlor,
    show ∂_ ν (0 : SpaceTime d → ℝ) = 0 from deriv_const ν 0]
  simp

open TensorSpecies Tensor in
/-- The Proca equation for a three times continuously differentiable potential `A` holds exactly
when its components solve the Klein–Gordon equation and it satisfies the Lorenz condition. The
Proca equation says that the divergence of the field strength is `-κ ^ 2` times the potential.
Here `κ` is a nonzero real number, the mass times the speed of light divided by the reduced
Planck constant. The Lorenz condition says that the divergence of the potential vanishes. -/
lemma forall_sum_deriv_toFieldStrength_eval_eq_iff {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ 3 A) {κ : ℝ} (hκ : κ ≠ 0) :
    (∀ x ν, ∑ μ, ∂_ μ (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) x =
      -κ ^ 2 * A x ν) ↔
      (∀ ν, dAlembertian (fun y => A y ν) = (-κ ^ 2) • fun y => A y ν) ∧
        ∑ μ, ∂_ μ (fun y => A y μ) = 0 := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le (by norm_num)
  have hc (μ : Fin 1 ⊕ Fin d) : ContDiff ℝ 3 (fun y => A y μ) := (contDiff_vector A).2 hA μ
  refine ⟨fun h => ?_, fun ⟨hbox, hlor⟩ => sum_deriv_toFieldStrength_eval_eq_neg_sq_mul hA2 hbox
    hlor⟩
  have hF (ν : Fin 1 ⊕ Fin d) : ∑ μ, ∂_ μ (minkowskiMatrix μ μ • ∂_ μ (fun y => A y ν) -
      minkowskiMatrix ν ν • ∂_ ν (fun y => A y μ)) = (-κ ^ 2) • fun y => A y ν := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← h x ν, Finset.sum_apply]
    simp only [toFieldStrength_eval_eq_smul_deriv_sub_smul_deriv
      (hA.differentiable (by norm_num))]
  have h0 := sum_deriv_sum_deriv_smul_deriv_sub_smul_deriv_eq_zero hc
  simp only [hF, deriv_const_smul _ _ ((hc _).differentiable (by norm_num)),
    ← Finset.smul_sum] at h0
  have hlor : ∑ μ, ∂_ μ (fun y => A y μ) = 0 :=
    (smul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 (pow_ne_zero 2 hκ))
  refine ⟨fun ν => ?_, hlor⟩
  funext x
  have h' := h x ν
  rw [sum_deriv_toFieldStrength_eval hA2, hlor,
    show ∂_ ν (0 : SpaceTime d → ℝ) = 0 from deriv_const ν 0] at h'
  simpa using h'

open TensorSpecies Tensor in
/-- For nonzero mass, a solution of the Proca equation is determined by its field strength. -/
lemma eq_of_toFieldStrength_eq_of_sum_deriv_toFieldStrength_eval_eq
    {A B : ElectromagneticPotential d} {κ : ℝ} (hκ : κ ≠ 0)
    (hA : ∀ x ν, ∑ μ, ∂_ μ (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) x =
      -κ ^ 2 * A x ν)
    (hB : ∀ x ν, ∑ μ, ∂_ μ (fun x => toScalar {B.toFieldStrength x | [μ] [ν]}ᵀ) x =
      -κ ^ 2 * B x ν)
    (h : A.toFieldStrength = B.toFieldStrength) : A = B := by
  ext x ν
  have h' := hA x ν
  rw [h, hB x ν] at h'
  exact (mul_left_cancel₀ (neg_ne_zero.2 (pow_ne_zero 2 hκ)) h').symm

open TensorSpecies Tensor in
/-- The field strength of a potential whose components solve the Klein–Gordon equation solves it
too. -/
lemma dAlembertian_toFieldStrength_eval {A : ElectromagneticPotential d} (hA : ContDiff ℝ 3 A)
    {κ : ℝ} (hbox : ∀ ν, dAlembertian (fun y => A y ν) = (-κ ^ 2) • fun y => A y ν)
    (μ ν : Fin 1 ⊕ Fin d) :
    dAlembertian (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) =
      (-κ ^ 2) • fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ := by
  have hc (σ : Fin 1 ⊕ Fin d) : ContDiff ℝ 3 (fun y => A y σ) := (contDiff_vector A).2 hA σ
  have hd (σ τ : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (∂_ σ (fun y => A y τ)) :=
    SpaceTime.contDiff_deriv σ _ (n := 2) (hc τ)
  have hbox' (σ τ : Fin 1 ⊕ Fin d) :
      dAlembertian (∂_ σ (fun y => A y τ)) = (-κ ^ 2) • ∂_ σ (fun y => A y τ) := by
    rw [← deriv_dAlembertian σ (hc τ), hbox τ,
      deriv_const_smul σ _ ((hc τ).differentiable (by norm_num))]
  have hs (σ τ : Fin 1 ⊕ Fin d) :
      ContDiff ℝ 2 (minkowskiMatrix σ σ • ∂_ σ (fun y => A y τ)) :=
    (hd σ τ).const_smul (minkowskiMatrix σ σ)
  rw [toFieldStrength_eval_eq_smul_deriv_sub_smul_deriv (hA.differentiable (by norm_num)),
    dAlembertian_sub (hs μ ν) (hs ν μ),
    dAlembertian_const_smul _ (hd μ ν), dAlembertian_const_smul _ (hd ν μ), hbox', hbox',
    smul_sub, smul_comm (minkowskiMatrix μ μ), smul_comm (minkowskiMatrix ν ν)]

/-!

## D. Translations

-/

open TensorSpecies Tensor in
/-- The field strength of a translated potential is the translated field strength. -/
lemma toFieldStrength_comp_sub (A : ElectromagneticPotential d) (a x : SpaceTime d) :
    (⟨fun y => A (y - a)⟩ : ElectromagneticPotential d).toFieldStrength x =
      A.toFieldStrength (x - a) := by
  refine toFieldStrength_apply_eq_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_eval_apply_eq_single, toFieldStrength_eval_apply_eq_single]
  have h (σ : Fin 1 ⊕ Fin d) :
      ∂_ σ (⟨fun y => A (y - a)⟩ : ElectromagneticPotential d) x = ∂_ σ A (x - a) :=
    congrFun (deriv_comp_sub σ A a) x
  rw [h, h]

end Electromagnetism.ElectromagneticPotential
