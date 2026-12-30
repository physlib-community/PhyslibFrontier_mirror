/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.Topology
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.BoostRotation
public import Mathlib.Topology.Algebra.Group.Subgroup
/-!

# The identity component of the complex Lorentz group

## i. Overview

We use pointwise convergence on four-vectors. In finite dimension this makes the action
jointly continuous in the transformation and the momentum. The identity component
`Subgroup.connectedComponentOfOne complexLorentzGroup` contains the longitudinal boosts
and transverse rotations with complex parameters, including space-time inversion.
We do not need a classification of all the components.

## ii. Key results

- `Lorentz.ComplexVector.continuous_complexLorentzGroup_apply` gives joint continuity.
- `Lorentz.ComplexVector.boostRotation_mem_connectedComponentOfOne` locates the family.

## iii. Table of contents

- A. Pointwise convergence and the action
- B. Group operations
- C. Boosts and rotations

## iv. References

-/

@[expose] public section

namespace Lorentz.ComplexVector

noncomputable section

/-!

## A. Pointwise convergence and the action

-/

instance : TopologicalSpace complexLorentzGroup :=
  TopologicalSpace.induced (fun L : complexLorentzGroup => ⇑L.val) inferInstance

lemma isEmbedding_complexLorentzGroup :
    Topology.IsEmbedding (fun L : complexLorentzGroup => ⇑L.val) :=
  ⟨⟨rfl⟩, fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h))⟩

instance : T2Space complexLorentzGroup := isEmbedding_complexLorentzGroup.t2Space

variable {X : Type*} [TopologicalSpace X] {L : X → complexLorentzGroup} {p : X → ComplexVector}

lemma continuous_complexLorentzGroup_iff :
    Continuous L ↔ ∀ q : ComplexVector, Continuous fun x => (L x).val q :=
  continuous_induced_rng.trans continuous_pi_iff

/-- A complex Lorentz transformation of a four-momentum varies continuously with both inputs. -/
lemma continuous_complexLorentzGroup_apply (hL : Continuous L) (hp : Continuous p) :
    Continuous fun x => (L x).val (p x) := by
  let b := (Pi.basisFun ℂ (Fin 1 ⊕ Fin 3)).map toFin13ℂEquiv.symm
  have hexp (x : X) : (L x).val (p x) = ∑ μ, (p x).val μ • (L x).val (b μ) := by
    conv => lhs; rw [← b.sum_repr (p x), map_sum]
    simp only [map_smul]
    rfl
  simp_rw [hexp]
  exact continuous_finsetSum _ fun μ _ => (continuous_iff_val.mp hp μ).smul
    (continuous_complexLorentzGroup_iff.mp hL (b μ))

/-!

## B. Group operations

-/

instance : IsTopologicalGroup complexLorentzGroup where
  continuous_mul := continuous_complexLorentzGroup_iff.mpr fun q =>
    continuous_complexLorentzGroup_apply (L := Prod.fst)
      (p := fun x => (x.2 : complexLorentzGroup).val q) continuous_fst
      (continuous_complexLorentzGroup_iff.mp continuous_snd q)
  continuous_inv := by
    refine continuous_complexLorentzGroup_iff.mpr fun u => continuous_iff_val.mpr fun μ => ?_
    let e : ComplexVector := ⟨Pi.single μ 1⟩
    have h : Continuous fun M : complexLorentzGroup => minkowskiProduct ((M⁻¹).val u) e := by
      simp_rw [minkowskiProduct_complexLorentzGroup_inv_apply]
      exact continuous_minkowskiProduct continuous_const
        (continuous_complexLorentzGroup_iff.mp continuous_id e)
    cases μ with
    | inl i => fin_cases i; simpa [e, minkowskiProduct_eq_val, Pi.single_apply] using h
    | inr i => simpa [e, minkowskiProduct_eq_val, Pi.single_apply] using h.neg

/-!

## C. Boosts and rotations

-/

/-- Complex longitudinal boosts and rotations about the longitudinal axis depend
continuously on the rapidity and angle. -/
lemma continuous_boostRotation {z w : X → ℂ} (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => boostRotation (z x) (w x) := by
  refine continuous_complexLorentzGroup_iff.mpr fun q => continuous_iff_val.mpr fun μ => ?_
  simp only [boostRotation_apply, boostRotationLinearMap_val]
  cases μ with
  | inl => simp; fun_prop
  | inr i => fin_cases i <;> simp <;> fun_prop

/-- Every complex boost along the first axis combined with a complex rotation about
that axis belongs to the identity component of the complex Lorentz group. -/
lemma boostRotation_mem_connectedComponentOfOne (z w : ℂ) :
    boostRotation z w ∈ Subgroup.connectedComponentOfOne complexLorentzGroup := by
  have h := isPreconnected_range (continuous_boostRotation
    (continuous_fst (X := ℂ) (Y := ℂ)) continuous_snd)
  exact h.subset_connectedComponent (x := 1) ⟨(0, 0), boostRotation_zero_zero⟩
    ⟨(z, w), rfl⟩

end

end Lorentz.ComplexVector
