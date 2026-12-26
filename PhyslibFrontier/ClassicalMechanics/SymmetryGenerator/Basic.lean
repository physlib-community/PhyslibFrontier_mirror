/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import PhyslibFrontier.ClassicalMechanics.InfinitesimalSymmetry.Basic
/-!

# The generators of a symmetry group

## i. Overview

Let a Lie group `G` act linearly on a real vector space `E` of configurations `φ`. The group
element `g` acts by the linear map `ρ g`, and `ρ` is a representation of `G`. The Lie algebra of
`G` is its tangent space at the identity. An element `X` of the Lie algebra is the velocity at the
identity of a curve in `G`. As the group element moves along the curve, the linear map `ρ g`
changes at the rate `symmetryGenerator I ρ X`. This linear map is the generator of the element `X`.
Close to the identity, the group moves a configuration by `φ ↦ φ + ε T φ`, where `T` is the
generator and `ε` is small.

If the group leaves a potential `V` invariant, `V (ρ g φ) = V φ`, then every generator is an
infinitesimal symmetry of `V`.

The map `I` in the Lean code is the model with corners of `G`, which fixes the coordinates used
on `G`. Most results only need `ρ` to be differentiable at the identity. Those about motion away
from the identity need `ρ` to be differentiable everywhere.

## ii. Key results

- `ClassicalMechanics.symmetryGenerator` : the generator of each element of the Lie algebra.
- `ClassicalMechanics.hasDerivAt_symmetryGenerator` : the generator is the rate of change of the
  group action along a curve through the identity.
- `ClassicalMechanics.hasDerivAt_mul_symmetryGenerator` : the rate of change of the group action
  along an integral curve of a left-invariant vector field.
- `ClassicalMechanics.isInfinitesimalSymmetry_symmetryGenerator` : the generators of a group that
  leaves the potential invariant are infinitesimal symmetries.

## iii. Table of contents

- A. The generators of a symmetry group
- B. The motion of a configuration under the group
- C. The generators of an invariance group of the potential

## iv. References

* C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Section 1.5.2 (a group of linear symmetries and its generators, which span the Lie
  algebra). <https://ar5iv.labs.arxiv.org/html/hep-th/9808176#Ch1.S5.SS2>.
  [ref: burgess_goldstone_2000]

-/

@[expose] public section

namespace ClassicalMechanics

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-!

## A. The generators of a symmetry group

-/

variable (I) in
/-- The generators of a Lie group `G` that acts on the configurations by the representation `ρ`.
The generator of an element of the Lie algebra is the derivative of `ρ` at the identity in the
direction of that element. -/
noncomputable def symmetryGenerator (ρ : G →* E →L[ℝ] E) :
    GroupLieAlgebra I G →ₗ[ℝ] E →L[ℝ] E :=
  (mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ 1).toLinearMap

variable {ρ : G →* E →L[ℝ] E}

lemma symmetryGenerator_apply (X : GroupLieAlgebra I G) :
    symmetryGenerator I ρ X = mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ 1 X :=
  rfl

/-- Along a curve `γ` in the group that passes through the identity with velocity `X`, the group
action changes at the rate given by the generator of `X`. -/
lemma hasDerivAt_symmetryGenerator (hρ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) ρ 1)
    {γ : ℝ → G} {X : GroupLieAlgebra I G} (hγ₀ : γ 0 = 1)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (ContinuousLinearMap.toSpanSingleton ℝ X)) :
    HasDerivAt (fun t => ρ (γ t)) (symmetryGenerator I ρ X) 0 := by
  have hρ' : HasMFDerivAt I 𝓘(ℝ, E →L[ℝ] E) ρ (γ 0) (mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ 1) :=
    hγ₀ ▸ hρ.hasMFDerivAt
  have hX : ContinuousLinearMap.toSpanSingleton ℝ (symmetryGenerator I ρ X) =
      (mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ 1).comp (ContinuousLinearMap.toSpanSingleton ℝ X) :=
    ContinuousLinearMap.ext fun t => ((mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ 1).map_smul t X).symm
  rw [hasDerivAt_iff_hasFDerivAt, hX]
  exact (hρ'.comp (0 : ℝ) hγ).hasFDerivAt

/-- When the group element moves away from `g` along the left-invariant vector field of `X`, the
group action changes at the rate `ρ g * T`, with `T` the generator of `X`. -/
lemma mfderiv_mulInvariantVectorField_eq_mul_symmetryGenerator [ContMDiffMul I 1 G]
    (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ) (g : G) (X : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ g (mulInvariantVectorField X g) =
      ρ g * symmetryGenerator I ρ X := by
  have hm : MDifferentiableAt I I (g * ·) (1 : G) :=
    (contMDiff_mul_left (I := I) (n := 1)).mdifferentiable one_ne_zero _
  have h₁ := (hρ (g * 1)).hasMFDerivAt.comp (1 : G) hm.hasMFDerivAt
  have h₂ := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (ρ g)).hasFDerivAt.hasMFDerivAt.comp (1 : G)
    (hρ 1).hasMFDerivAt
  have h : ρ ∘ (g * ·) = ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (ρ g) ∘ ρ :=
    funext fun k => map_mul ρ g k
  rw [h] at h₁
  have h₃ := congrArg (· X) (hasMFDerivAt_unique h₁ h₂)
  rw [mul_one] at h₃
  exact h₃

/-- Along an integral curve `γ` of the left-invariant vector field of `X`, the group action changes
at the rate `ρ (γ t) * T`, with `T` the generator of `X`. -/
lemma hasDerivAt_mul_symmetryGenerator [ContMDiffMul I 1 G]
    (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ) {γ : ℝ → G} {X : GroupLieAlgebra I G} {t : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t)))) :
    HasDerivAt (fun s => ρ (γ s)) (ρ (γ t) * symmetryGenerator I ρ X) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← mfderiv_mulInvariantVectorField_eq_mul_symmetryGenerator hρ]
  refine ((hρ (γ t)).hasMFDerivAt.comp t hγ).hasFDerivAt.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun s => (mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ (γ t)).map_smul s _

/-!

## B. The motion of a configuration under the group

-/

/-- As the group element moves away from the identity in the direction `X`, the configuration `φ`
moves in the direction given by the generator of `X` acting on `φ`. -/
lemma mfderiv_apply_eq_symmetryGenerator (hρ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) ρ 1)
    (φ : E) (X : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ, E) (fun g => ρ g φ) 1 X = symmetryGenerator I ρ X φ :=
  congrArg (· X) ((ContinuousLinearMap.apply ℝ E φ).hasFDerivAt.hasMFDerivAt.comp (1 : G)
    hρ.hasMFDerivAt).mfderiv

/-!

## C. The generators of an invariance group of the potential

-/

/-- When a Lie group leaves the potential `V` invariant, `V (ρ g φ) = V φ`, each of its generators
is an infinitesimal symmetry of `V`. -/
lemma isInfinitesimalSymmetry_symmetryGenerator {V : E → ℝ}
    (hρ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) ρ 1) (hV : Differentiable ℝ V)
    (hVρ : ∀ g φ, V (ρ g φ) = V φ) (X : GroupLieAlgebra I G) :
    IsInfinitesimalSymmetry V (symmetryGenerator I ρ X) := fun φ => by
  have hV' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) V (ρ 1 φ) (fderiv ℝ V φ) := by
    rw [map_one, one_apply_eq_self]
    exact (hV φ).hasFDerivAt.hasMFDerivAt
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (fun g => ρ g φ) 1 :=
    (ContinuousLinearMap.apply ℝ E φ).differentiableAt.mdifferentiableAt.comp (1 : G) hρ
  have h := (hV'.comp (1 : G) hφ.hasMFDerivAt).mfderiv
  have hconst : (V ∘ fun g => ρ g φ) = fun _ : G => V φ := funext fun g => hVρ g φ
  rw [hconst, mfderiv_const] at h
  rw [← mfderiv_apply_eq_symmetryGenerator hρ φ X]
  exact (congrArg (· X) h).symm

end ClassicalMechanics
