/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer.Basic
/-!

# The Lie algebra of internal symmetries

## i. Overview

A group acts on the one-particle states, for example through Lorentz transformations. An
internal symmetry is a symmetry of scattering that commutes with the momentum operators and is
unchanged by the state action of every group element. Sums, multiples and commutators of
internal symmetries are again internal, so they form a Lie algebra. The identity generator is
internal.

## ii. Key results

- `PairChannel.internalSymmetryAlgebra` : the Lie algebra of internal symmetries.
- `PairChannel.mem_internalSymmetryAlgebra_iff_commute` : internal symmetries are those commuting
  with the state action.
- `PairChannel.lie_internalSymmetryAlgebraOne_left` : the identity generator commutes with every
  internal symmetry.

## iii. Table of contents

- A. Internal symmetries

## iv. References

* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].
* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the internal symmetry algebra [ref: weinberg2000_qft3].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {ι G : Type*} [Group G]
variable (S : Module.End ℂ (H ⊗[ℂ] H)) (P : ι → Module.End ℂ H)
variable (U : G →* (H ≃ₗ[ℂ] H))

/-!

## A. Internal symmetries

-/

/-- The Lie algebra of the symmetries of the scattering block `S` commuting with the momentum
operators `P` that are unchanged by the state action `U` of every group element. -/
def internalSymmetryAlgebra : LieSubalgebra ℂ (translationCentralizer S P) where
  carrier := {Q | ∀ g, (U g).conj (Q : Module.End ℂ H) = Q}
  zero_mem' g := by simp
  add_mem' {Q R} hQ hR g := by
    simp only [Set.mem_ofPred_eq] at hQ hR
    rw [AddMemClass.coe_add, map_add, hQ g, hR g]
  smul_mem' a Q hQ g := by
    simp only [Set.mem_ofPred_eq] at hQ
    rw [SetLike.val_smul, map_smul, hQ g]
  lie_mem' {Q R} hQ hR g := by
    simp only [Set.mem_ofPred_eq] at hQ hR
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, map_sub,
      Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearEquiv.conj_comp,
      LinearEquiv.conj_comp, hQ g, hR g]

variable {S P U} {Q : translationCentralizer S P}

lemma mem_internalSymmetryAlgebra_iff : Q ∈ internalSymmetryAlgebra S P U ↔
    ∀ g, (U g).conj (Q : Module.End ℂ H) = Q := Iff.rfl

/-- A symmetry commuting with translations is internal exactly when it commutes with the state
action of every group element. -/
lemma mem_internalSymmetryAlgebra_iff_commute : Q ∈ internalSymmetryAlgebra S P U ↔
    ∀ g, Commute ((U g : H ≃ₗ[ℂ] H) : Module.End ℂ H) Q := by
  refine forall_congr' fun g => ⟨fun hg => ?_, fun hg => ?_⟩
  · rw [commute_iff_eq]
    ext v
    simpa using (congrArg (U g) (LinearMap.congr_fun hg.symm (U g v))).symm
  · ext v
    simpa using LinearMap.congr_fun hg.eq ((U g).symm v)

/-- The identity generator is an internal symmetry. -/
lemma one_mem_internalSymmetryAlgebra :
    (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) ∈
      internalSymmetryAlgebra S P U := fun g => by
  simp [Module.End.one_eq_id, LinearEquiv.conj_id]

/-- The identity generator, as an internal symmetry. -/
abbrev internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U :=
  ⟨⟨1, one_mem_translationCentralizer⟩, one_mem_internalSymmetryAlgebra⟩

/-- The identity generator commutes with every internal symmetry. -/
lemma lie_internalSymmetryAlgebraOne_left (Q : internalSymmetryAlgebra S P U) :
    ⁅(internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U), Q⁆ = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, Ring.lie_def]
  simp

/-- Every internal symmetry commutes with the identity generator. -/
lemma lie_internalSymmetryAlgebraOne_right (Q : internalSymmetryAlgebra S P U) :
    ⁅Q, (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U)⁆ = 0 := by
  rw [← lie_skew, lie_internalSymmetryAlgebraOne_left, neg_zero]

/-- On a one-particle space with a nonzero state, the identity generator is a nonzero internal
symmetry. -/
lemma internalSymmetryAlgebraOne_ne_zero [Nontrivial H] :
    (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) ≠ 0 := fun h0 => by
  have h1 : (1 : Module.End ℂ H) = 0 :=
    congrArg (fun Q : internalSymmetryAlgebra S P U => ((Q : translationCentralizer S P) :
      Module.End ℂ H)) h0
  exact one_ne_zero h1

end PairChannel
