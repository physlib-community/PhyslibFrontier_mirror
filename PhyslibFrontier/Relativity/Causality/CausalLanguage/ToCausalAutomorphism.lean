/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.OrthochronousPoincareSubgroup
public import PhyslibFrontier.Relativity.Poincare.ISL2C
/-!

# The inhomogeneous SL(2, ℂ) as symmetries of cause and effect

## i. Overview

In `3 + 1` dimensions the quantum theory of particles uses the inhomogeneous `SL(2, ℂ)`, written
`ISL(2, ℂ)`. It is the double cover of the restricted Poincaré group. Its elements act on spacetime,
and they preserve cause and effect.

In this module we connect this group to the causal language. Each element of `ISL(2, ℂ)` gives an
automorphism of the causal order, and this assignment is a group homomorphism. Each such
automorphism preserves the Minkowski interval, so it lies in the orthochronous Poincaré group. Only
the two elements which act trivially on spacetime, `⟨0, 1⟩` and `⟨0, -1⟩`, give the identity. The
automorphisms which arise are exactly the restricted Poincaré transformations, a restricted Lorentz
transformation followed by a translation.

## ii. Key results

- `Lorentz.ISL2C.toCausalAutomorphism` : the group homomorphism from `ISL(2, ℂ)` to the
  automorphisms of the causal order of Minkowski spacetime.
- `Lorentz.ISL2C.toCausalAutomorphism_mem_orthochronousPoincareSubgroup` : the automorphism given by
  an element of `ISL(2, ℂ)` lies in the orthochronous Poincaré group.
- `Lorentz.ISL2C.toCausalAutomorphism_eq_one_iff` : only `⟨0, 1⟩` and `⟨0, -1⟩` give the identity
  automorphism.
- `Lorentz.ISL2C.mem_range_toCausalAutomorphism_iff` : the automorphisms given by `ISL(2, ℂ)` are
  exactly the restricted Poincaré transformations.

## iii. Table of contents

- A. The homomorphism
- B. Its kernel and range

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, the universal covering of the Lorentz group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

open FirstOrder Language Language.causal

namespace Lorentz

namespace ISL2C

open SL2C

/-!

## A. The homomorphism

-/

/-- The group homomorphism which sends an element of `ISL(2, ℂ)` to the automorphism of the causal
order given by its action on spacetime. -/
noncomputable def toCausalAutomorphism :
    ISL2C →* (SpaceTime 3 ≃[Language.causal] SpaceTime 3) where
  toFun g := equivOfCausalFuture (MulAction.toPerm g) fun p q => by
    simp only [MulAction.toPerm_apply, SpaceTime.mem_causalFuture_iff, causallyFollows_smul_iff]
  map_one' := FirstOrder.Language.Equiv.ext fun p => one_smul ISL2C p
  map_mul' g h := FirstOrder.Language.Equiv.ext fun p => mul_smul g h p

/-- The automorphism given by an element of `ISL(2, ℂ)` acts on an event as the element does. -/
@[simp]
lemma toCausalAutomorphism_apply (g : ISL2C) (p : SpaceTime 3) :
    toCausalAutomorphism g p = g • p := rfl

/-- The automorphism given by an element of `ISL(2, ℂ)` applies the Lorentz transformation of its
matrix and then its translation, with no dilation. -/
lemma toCausalAutomorphism_eq_dilationLorentzTranslation (g : ISL2C) :
    toCausalAutomorphism g = SpaceTime.dilationLorentzTranslation one_pos
      (toLorentzGroup_isOrthochronous g.lorentz) g.translation :=
  FirstOrder.Language.Equiv.ext fun p => by
    rw [toCausalAutomorphism_apply, SpaceTime.dilationLorentzTranslation_apply, one_smul, smul_def]

/-- The automorphism given by an element of `ISL(2, ℂ)` lies in the orthochronous Poincaré group,
so it preserves the Minkowski interval. -/
lemma toCausalAutomorphism_mem_orthochronousPoincareSubgroup (g : ISL2C) :
    toCausalAutomorphism g ∈ SpaceTime.orthochronousPoincareSubgroup 3 :=
  SpaceTime.mem_orthochronousPoincareSubgroup_iff.mpr (minkowskiProduct_smul_sub_smul g)

/-!

## B. Its kernel and range

-/

/-- An element of `ISL(2, ℂ)` gives the identity automorphism exactly when it has no translation and
its matrix is `1` or `-1`. -/
lemma toCausalAutomorphism_eq_one_iff (g : ISL2C) :
    toCausalAutomorphism g = 1 ↔ g.translation = 0 ∧ (g.lorentz.1 = 1 ∨ g.lorentz.1 = -1) := by
  rw [← forall_smul_eq_self_iff]
  exact ⟨fun h p => DFunLike.congr_fun h p, fun h => FirstOrder.Language.Equiv.ext h⟩

/-- An automorphism of the causal order is given by an element of `ISL(2, ℂ)` exactly when it is a
restricted Lorentz transformation followed by a translation. -/
lemma mem_range_toCausalAutomorphism_iff (f : SpaceTime 3 ≃[Language.causal] SpaceTime 3) :
    f ∈ toCausalAutomorphism.range ↔
      ∃ (Λ : LorentzGroup.restricted 3) (a : SpaceTime 3), ∀ p, f p = Λ.1 • p + a := by
  refine ⟨?_, fun ⟨Λ, a, hf⟩ => ?_⟩
  · rintro ⟨g, rfl⟩
    exact ⟨toRestrictedLorentzGroup g.lorentz, g.translation, smul_def g⟩
  · obtain ⟨g, hg⟩ := exists_smul_eq_lorentzGroup_smul_add Λ a
    exact ⟨g, FirstOrder.Language.Equiv.ext fun p => (hg p).trans (hf p).symm⟩

end ISL2C

end Lorentz
