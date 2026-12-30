/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationFactor
/-!

# Inertial clock comparisons under causal automorphisms

## i. Overview

With at least two spatial dimensions, every symmetry of the causal order of Minkowski spacetime
preserves ratios of inertial proper times. Fixing the elapsed time on one inertial clock to a
positive value reduces this symmetry group to the orthochronous Poincaré group.

## ii. Key results

- `SpaceTime.properTimeBetween_map_div_properTimeBetween_map` : with at least two spatial
  dimensions every causal automorphism preserves ratios of inertial proper times.
- `SpaceTime.mem_orthochronousPoincareSubgroup_iff_properTimeBetween_map_eq` : with at least
  two spatial dimensions a causal automorphism is an orthochronous Poincaré transformation
  exactly when it preserves one specified positive inertial proper time.

## iii. Table of contents

- A. Clock comparisons under all causal automorphisms

## iv. References

- No references.

-/

@[expose] public section

open FirstOrder Language Language.causal

namespace SpaceTime

variable {d : ℕ}

/-!

## A. Clock comparisons under all causal automorphisms

-/

variable (f : SpaceTime (d + 2) ≃[Language.causal] SpaceTime (d + 2))

/-- With at least two spatial dimensions every causal automorphism preserves ratios of
inertial proper times. -/
lemma properTimeBetween_map_div_properTimeBetween_map (c : SpeedOfLight)
    (p q x y : SpaceTime (d + 2)) :
    properTimeBetween c (f p) (f q) / properTimeBetween c (f x) (f y) =
      properTimeBetween c p q / properTimeBetween c x y := by
  let h : dilationLorentzTranslationSubgroup (d + 2) :=
    ⟨f, dilationLorentzTranslationSubgroup_eq_top.symm ▸ Subgroup.mem_top f⟩
  rw [show f = h.val from rfl, properTimeBetween_map_eq_dilationFactor_mul,
    properTimeBetween_map_eq_dilationFactor_mul,
    mul_div_mul_left _ _ (dilationFactor _ h).property.ne']

/-- With at least two spatial dimensions a causal automorphism is an orthochronous Poincaré
transformation exactly when it preserves a given positive inertial proper time. -/
lemma mem_orthochronousPoincareSubgroup_iff_properTimeBetween_map_eq {c : SpeedOfLight}
    {p q : SpaceTime (d + 2)} (ht : 0 < properTimeBetween c p q) :
    f ∈ orthochronousPoincareSubgroup (d + 2) ↔
      properTimeBetween c (f p) (f q) = properTimeBetween c p q := by
  let h : dilationLorentzTranslationSubgroup (d + 2) :=
    ⟨f, dilationLorentzTranslationSubgroup_eq_top.symm ▸ Subgroup.mem_top f⟩
  rw [show f = h.val from rfl, mem_orthochronousPoincareSubgroup_iff_dilationFactor_eq_one,
    Subtype.ext_iff, dilationFactor_eq_properTimeBetween_map_div h ht,
    show ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 from rfl,
    div_eq_one_iff_eq ht.ne']

end SpaceTime
