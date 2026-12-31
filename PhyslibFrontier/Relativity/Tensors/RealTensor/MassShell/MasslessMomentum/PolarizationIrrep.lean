/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.PhotonHelicityMap
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.LinearBasis
/-!

# Irreducibility of the real and complex photon polarizations

## i. Overview

The two helicities of a photon give separate invariant lines over the complex numbers.
Over the real numbers there is no such splitting. For a photon travelling along z, a
quarter turn about z takes any nonzero real polarization to an independent one. Together
they span the whole real polarization plane.

## ii. Key results

- `Lorentz.Vector.span_pair_littleGroupRep_axialRotation_pi_div_four` : a nonzero polarization
  and its quarter turn span the polarization plane.
- `Lorentz.Vector.isIrreducible_littleGroupRep_masslessMomentum` : the real little-group
  representation of the photon is irreducible.

- `Lorentz.Vector.not_isIrreducible_complexLittleGroupRep_masslessMomentum` : a single
  helicity gives a proper invariant subspace.

## iii. Table of contents

- A. Generating the polarization plane
- B. Real irreducibility
- C. Complex reducibility

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace
open Real

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Generating the polarization plane

-/

/-- A nonzero real photon polarization and its image under a quarter turn about the photon’s
direction of travel span the polarization plane. -/
lemma span_pair_littleGroupRep_axialRotation_pi_div_four (hE : E ≠ 0)
    {v : PolarizationSpace (masslessMomentum c E (2 : Fin 3))} (hv : v ≠ 0) :
    Submodule.span ℝ {v, littleGroupRep _ (axialRotation c hE (Circle.exp (π / 4))) v} = ⊤ := by
  set e := (linearBasis c hE).equivFun
  set w := littleGroupRep _ (axialRotation c hE (Circle.exp (π / 4))) v
  have hw : e w = ![-e v 1, e v 0] :=
    linearBasis_equivFun_littleGroupRep_axialRotation_pi_div_four hE v
  have hd : e v 0 ^ 2 + e v 1 ^ 2 ≠ 0 := by
    intro h
    apply hv
    apply e.injective
    rw [map_zero]
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact show e v 0 = 0 by nlinarith [sq_nonneg (e v 1)]
    · exact show e v 1 = 0 by nlinarith [sq_nonneg (e v 0)]
  rw [eq_top_iff]
  intro u _
  let d := e v 0 ^ 2 + e v 1 ^ 2
  let a := (e v 0 * e u 0 + e v 1 * e u 1) / d
  let b := (e v 0 * e u 1 - e v 1 * e u 0) / d
  have hu : u = a • v + b • w := by
    apply e.injective
    rw [map_add, map_smul, map_smul, hw]
    funext i
    fin_cases i <;> simp [a, b, d] <;> field_simp <;> ring
  rw [hu]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-!

## B. Real irreducibility

-/

/-- The lifted little group acts irreducibly on the real polarizations of a photon moving
along z. -/
lemma isIrreducible_littleGroupRep_masslessMomentum (hE : E ≠ 0) :
    (littleGroupRep (masslessMomentum c E (2 : Fin 3))).IsIrreducible := by
  have : Nontrivial (PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :=
    ⟨_, _, (linearBasis c hE).ne_zero 0⟩
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => ?_ }
  by_cases h : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine Or.inr (Subrepresentation.toSubmodule_injective (show W.toSubmodule = ⊤ from ?_))
  rw [eq_top_iff, ← span_pair_littleGroupRep_axialRotation_pi_div_four hE hv', Submodule.span_le]
  exact Set.insert_subset hv (Set.singleton_subset_iff.mpr (W.apply_mem_toSubmodule _ hv))

/-!

## C. Complex reducibility

-/

/-- The complex photon polarizations form a reducible representation of the little group. -/
lemma not_isIrreducible_complexLittleGroupRep_masslessMomentum (hE : E ≠ 0) :
    ¬ (complexLittleGroupRep (masslessMomentum c E (2 : Fin 3))).IsIrreducible := by
  intro h
  rcases Representation.IsIrreducible.surjective_or_eq_zero (photonHelicityMap c hE 1) with hs | hz
  · obtain ⟨a, ha⟩ := hs (photonHelicityMap c hE (-1) 1)
    have he : photonHelicityEquiv c hE (a, 0) = photonHelicityEquiv c hE (0, 1) := by
      simp only [photonHelicityEquiv_eq_add_photonHelicityMap, map_zero, add_zero, zero_add, ha]
    exact zero_ne_one (congrArg Prod.snd ((EquivLike.injective _) he))
  · exact zero_ne_one (photonHelicityMap_injective (c := c) hE 1 (by rw [hz]; rfl))

end Vector

end Lorentz
