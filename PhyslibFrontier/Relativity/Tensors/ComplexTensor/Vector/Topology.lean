/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.MinkowskiProduct
/-!

# Topology of complex Lorentz vectors

## i. Overview

Complex four-momenta converge when each of their four complex components converges.
This topology does not require a positive definite interpretation of the Lorentz metric.

## ii. Key results

- `Lorentz.ComplexVector.continuous_iff_val` tests continuity component by component.
- `Lorentz.ComplexVector.continuous_minkowskiProduct` gives joint continuity.
- `Lorentz.ComplexVector.continuous_imaginaryPart` gives continuity of the imaginary part.

## iii. Table of contents

- A. Component topology
- B. Continuous operations
- C. The imaginary part

## iv. References

-/

@[expose] public section

namespace Lorentz.ComplexVector

/-!

## A. Component topology

-/

noncomputable instance : TopologicalSpace ComplexVector :=
  TopologicalSpace.induced val inferInstance

lemma isEmbedding_val : Topology.IsEmbedding val :=
  ⟨⟨rfl⟩, fun _ _ => ComplexVector.ext _ _⟩

instance : T2Space ComplexVector := isEmbedding_val.t2Space

variable {X : Type*} [TopologicalSpace X] {p q : X → ComplexVector}

lemma continuous_iff_val : Continuous p ↔ ∀ μ, Continuous fun x => (p x).val μ :=
  continuous_induced_rng.trans continuous_pi_iff

lemma continuous_val (μ : Fin 1 ⊕ Fin 3) : Continuous fun p : ComplexVector => p.val μ :=
  continuous_iff_val.mp continuous_id μ

/-!

## B. Continuous operations

-/

instance : ContinuousAdd ComplexVector where
  continuous_add := continuous_iff_val.mpr fun μ =>
    ((continuous_val μ).comp continuous_fst).add ((continuous_val μ).comp continuous_snd)

instance : IsTopologicalAddGroup ComplexVector where
  continuous_neg := continuous_iff_val.mpr fun μ => (continuous_val μ).neg

instance : ContinuousSMul ℂ ComplexVector where
  continuous_smul := continuous_iff_val.mpr fun μ =>
    continuous_fst.mul ((continuous_val μ).comp continuous_snd)

/-- The complex bilinear Minkowski product varies continuously with both four-momenta. -/
lemma continuous_minkowskiProduct (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x => minkowskiProduct (p x) (q x) := by
  simp only [minkowskiProduct_eq_val]
  have h (μ : Fin 1 ⊕ Fin 3) :=
    (continuous_iff_val.mp hp μ).mul (continuous_iff_val.mp hq μ)
  exact (h _).sub (continuous_finsetSum _ fun _ _ => h _)

/-!

## C. The imaginary part

-/

/-- Taking the imaginary part of a complex four-vector is continuous. -/
lemma continuous_imaginaryPart : Continuous imaginaryPart :=
  Vector.continuous_of_apply _ fun μ => Complex.continuous_im.comp (continuous_val μ)

end Lorentz.ComplexVector
