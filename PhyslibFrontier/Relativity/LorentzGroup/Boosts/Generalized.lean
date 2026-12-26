/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Generalized
import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# Generalized boosts between timelike vectors

## i. Overview

Physlib's `LorentzGroup.generalizedBoost` is the boost which maps one four-velocity to another.
Four-velocities are the future-directed vectors with Minkowski square one. In this module we show
that these boosts also relate any two future-directed timelike vectors with the same Minkowski
square. For example, a boost relates any two four-momenta of a massive particle.

The case where the particle starts at rest is
`Lorentz.Vector.exists_generalizedBoost_smul_restMomentum_eq`, in
`PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic`.

## ii. Key results

- `LorentzGroup.exists_generalizedBoost_smul_eq` : a boost relates any two future-directed timelike
  vectors with the same Minkowski square.

## iii. Table of contents

- A. Boosts between timelike vectors

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

open Lorentz Lorentz.Vector

namespace LorentzGroup

variable {d : ℕ} {u v : Lorentz.Vector d}

/-!

## A. Boosts between timelike vectors

-/

/-- A boost relates any two future-directed timelike vectors with the same Minkowski square. -/
lemma exists_generalizedBoost_smul_eq (huv : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) (hu : 0 < ⟪u, u⟫ₘ)
    (hut : 0 < u.timeComponent) (hvt : 0 < v.timeComponent) :
    ∃ a b : Velocity d, generalizedBoost a b • u = v := by
  obtain ⟨c, hc, hcu⟩ := exists_pos_minkowskiProduct_smul_self_eq (u := u)
    (v := basis (Sum.inl 0)) (by rw [minkowskiProduct_basis_inl_self]; positivity)
  rw [minkowskiProduct_basis_inl_self] at hcu
  have hcv : ⟪c • v, c • v⟫ₘ = 1 := by
    rw [minkowskiProduct_smul_self, ← huv, ← minkowskiProduct_smul_self, hcu]
  let a : Velocity d := ⟨c • u, hcu, by rw [timeComponent_smul]; positivity⟩
  let b : Velocity d := ⟨c • v, hcv, by rw [timeComponent_smul]; positivity⟩
  have h : generalizedBoost a b • (c • u) = c • v := generalizedBoost_apply_fst a b
  rw [← actionCLM_apply, map_smul, actionCLM_apply] at h
  exact ⟨a, b, smul_right_injective _ hc.ne' h⟩

end LorentzGroup
