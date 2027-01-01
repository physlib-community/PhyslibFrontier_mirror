/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer.InternalSymmetryAlgebra.Basic
public import PhyslibFrontier.QFT.MomentumSector.SectorMeanCharge
/-!

# The traceless part of an internal symmetry

## i. Overview

An internal symmetry `Q` acts on the sharp states of momentum `p` through `sectorAction p Q`
(Weinberg's `b(p)`), with mean charge `sectorMeanCharge p Q`. Removing this mean charge times the
identity generator leaves the traceless part of `Q` at `p`. It is again an internal symmetry, and
its action on the sharp states of momentum `p` has zero trace.

The identity generator commutes with every internal symmetry, and commutators have zero mean
charge. So taking the traceless part preserves commutators, and is a Lie algebra homomorphism
from the internal symmetry algebra to itself. On a nonzero sector it keeps the internal
symmetries of zero mean charge, and removes exactly the multiples of the identity.

## ii. Key results

- `PairChannel.internalTracelessPart` : the traceless part of an internal symmetry at a momentum.
- `PairChannel.smul_internalSymmetryAlgebraOne_add_internalTracelessPart` : an internal symmetry
  is its mean charge times the identity plus its traceless part.
- `PairChannel.trace_sectorAction_internalTracelessPart` : the traceless part acts with zero trace.
- `PairChannel.internalTracelessPart_eq_self_iff` : the traceless part keeps exactly the internal
  symmetries of zero mean charge.
- `PairChannel.internalTracelessPart_eq_zero_iff` : the traceless part removes exactly the
  multiples of the identity.

## iii. Table of contents

- A. The traceless part
- B. On a nonzero sector

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` and its abelian part
  [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {U : G →* (H ≃ₗ[ℂ] H)}

/-!

## A. The traceless part

-/

/-- The traceless part of an internal symmetry at the momentum `p`, the symmetry minus its mean
charge on the sharp states of momentum `p` times the identity generator. -/
def internalTracelessPart (p : Lorentz.Vector d) :
    internalSymmetryAlgebra S P U →ₗ⁅ℂ⁆ internalSymmetryAlgebra S P U where
  toFun Q := Q - sectorMeanCharge p (Q : translationCentralizer S P) • internalSymmetryAlgebraOne
  map_add' Q R := by
    rw [AddMemClass.coe_add, map_add, add_smul]
    abel
  map_smul' a Q := by
    rw [SetLike.val_smul, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]
  map_lie' {Q R} := by
    simp only [LieSubalgebra.coe_bracket, sectorMeanCharge_lie, zero_smul, sub_lie, lie_sub,
      smul_lie, lie_smul, lie_internalSymmetryAlgebraOne_left,
      lie_internalSymmetryAlgebraOne_right, _root_.smul_zero, sub_zero]

variable {p : Lorentz.Vector d} {Q : internalSymmetryAlgebra S P U}

lemma internalTracelessPart_apply : internalTracelessPart p Q =
    Q - sectorMeanCharge p (Q : translationCentralizer S P) • internalSymmetryAlgebraOne := rfl

/-- An internal symmetry is its mean charge on the sharp states of a momentum times the identity,
plus its traceless part there. -/
lemma smul_internalSymmetryAlgebraOne_add_internalTracelessPart :
    sectorMeanCharge p (Q : translationCentralizer S P) • internalSymmetryAlgebraOne +
      internalTracelessPart p Q = Q := by
  rw [internalTracelessPart_apply, add_sub_cancel]

/-- The commutator of the traceless parts of two internal symmetries at a momentum is the
commutator of the two symmetries. -/
lemma lie_internalTracelessPart (R : internalSymmetryAlgebra S P U) :
    ⁅internalTracelessPart p Q, internalTracelessPart p R⁆ = ⁅Q, R⁆ := by
  rw [internalTracelessPart_apply, internalTracelessPart_apply, sub_lie, lie_sub, lie_sub,
    smul_lie, smul_lie, lie_smul, lie_internalSymmetryAlgebraOne_left,
    lie_internalSymmetryAlgebraOne_right, lie_smul, lie_internalSymmetryAlgebraOne_left]
  simp only [_root_.smul_zero, sub_zero]

/-- Two internal symmetries with the same mean charge on the sharp states of a momentum and the
same traceless part there are equal. -/
lemma eq_of_internalTracelessPart_eq {R : internalSymmetryAlgebra S P U}
    (hz : sectorMeanCharge p (Q : translationCentralizer S P) =
      sectorMeanCharge p (R : translationCentralizer S P))
    (he : internalTracelessPart p Q = internalTracelessPart p R) : Q = R := by
  rw [← smul_internalSymmetryAlgebraOne_add_internalTracelessPart (p := p) (Q := Q), hz, he,
    smul_internalSymmetryAlgebraOne_add_internalTracelessPart]

/-!

## B. On a nonzero sector

-/

section NonzeroSector

variable (hp : Module.finrank ℂ (momentumSector P p) ≠ 0)
include hp

/-- The traceless part of an internal symmetry at a momentum has zero mean charge there. -/
lemma sectorMeanCharge_internalTracelessPart :
    sectorMeanCharge p ((internalTracelessPart p Q : internalSymmetryAlgebra S P U) :
      translationCentralizer S P) = 0 := by
  rw [internalTracelessPart_apply, AddSubgroupClass.coe_sub, SetLike.val_smul, map_sub, map_smul,
    sectorMeanCharge_one hp, smul_eq_mul, mul_one, sub_self]

/-- The traceless part of an internal symmetry at a momentum acts on the sharp states of that
momentum with zero trace. -/
lemma trace_sectorAction_internalTracelessPart :
    LinearMap.trace ℂ _ (sectorAction p ((internalTracelessPart p Q :
      internalSymmetryAlgebra S P U) : translationCentralizer S P)) = 0 :=
  (trace_sectorAction_eq_zero_iff hp).mpr (sectorMeanCharge_internalTracelessPart hp)

/-- The traceless part of the identity generator vanishes. -/
lemma internalTracelessPart_internalSymmetryAlgebraOne :
    internalTracelessPart p (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) = 0 := by
  rw [internalTracelessPart_apply, sectorMeanCharge_one hp, one_smul, sub_self]

/-- The traceless part of an internal symmetry at a momentum is the symmetry itself exactly when
its mean charge there vanishes. -/
lemma internalTracelessPart_eq_self_iff :
    internalTracelessPart p Q = Q ↔ sectorMeanCharge p (Q : translationCentralizer S P) = 0 := by
  refine ⟨fun he => ?_, fun h0 => by rw [internalTracelessPart_apply, h0, zero_smul, sub_zero]⟩
  rw [← he]
  exact sectorMeanCharge_internalTracelessPart hp

/-- Taking the traceless part of an internal symmetry twice gives its traceless part. -/
lemma internalTracelessPart_internalTracelessPart :
    internalTracelessPart p (internalTracelessPart p Q) = internalTracelessPart p Q :=
  (internalTracelessPart_eq_self_iff hp).mpr (sectorMeanCharge_internalTracelessPart hp)

/-- The traceless part of an internal symmetry vanishes exactly when the symmetry is a multiple of
the identity. -/
lemma internalTracelessPart_eq_zero_iff :
    internalTracelessPart p Q = 0 ↔ ∃ z : ℂ, Q = z • internalSymmetryAlgebraOne := by
  refine ⟨fun h0 => ⟨_, (sub_eq_zero.mp h0)⟩, ?_⟩
  rintro ⟨z, rfl⟩
  rw [map_smul, internalTracelessPart_internalSymmetryAlgebraOne hp, _root_.smul_zero]

/-- The internal symmetries with vanishing traceless part are the multiples of the identity. -/
lemma ker_internalTracelessPart :
    (internalTracelessPart p : internalSymmetryAlgebra S P U →ₗ⁅ℂ⁆ _).ker.toSubmodule =
      ℂ ∙ (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) := by
  ext Q
  rw [LieSubmodule.mem_toSubmodule, LieHom.mem_ker, internalTracelessPart_eq_zero_iff hp,
    Submodule.mem_span_singleton]
  exact exists_congr fun z => eq_comm

end NonzeroSector

end PairChannel
