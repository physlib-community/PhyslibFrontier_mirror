/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.IsLorentzCovariant.InternalTracelessPart
public import Mathlib.Algebra.Lie.Prod
/-!

# The internal symmetry algebra of a massive particle as a product

## i. Overview

An internal symmetry `Q` has a mean charge on the particle at rest, and a traceless part, `Q`
minus this mean charge times the identity generator.

Here the group acts covariantly, through every proper orthochronous Lorentz transformation, and
the mass is positive. Then the traceless part has zero trace on every sector of the mass shell.
Sending an internal symmetry to its mean charge at rest and its traceless part is a Lie algebra
isomorphism. Its target is the product of the complex numbers, where all brackets vanish, with the
ideal of internal symmetries with zero trace on the shell. So the internal symmetry algebra is a
one-dimensional abelian algebra, spanned by the identity, times this ideal. The abelian factor is
the `u(1)` of the mean charge in the Coleman–Mandula theorem.

## ii. Key results

- `PairChannel.IsLorentzCovariant.internalSymmetryAlgebraEquivProd` : the Lie algebra isomorphism
  between the internal symmetries and the product of the complex numbers with the ideal.
- `PairChannel.IsLorentzCovariant.internalSymmetryAlgebraEquivProd_internalSymmetryAlgebraOne` :
  the identity goes to the mean charge one and the traceless part zero.
- `PairChannel.IsLorentzCovariant.internalSymmetryAlgebraEquivProd_apply_of_mem` : an internal
  symmetry with zero trace on the shell goes to the mean charge zero and to itself.

## iii. Table of contents

- A. The isomorphism
- B. The identity and the ideal

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` as a sum of an abelian and a
  semisimple part [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Lorentz.Vector

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {U : G →* (H ≃ₗ[ℂ] H)} {Λ : G →* LorentzGroup d} (h : IsLorentzCovariant P Λ U)
variable {c : SpeedOfLight} {m : ℝ}
variable (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
  (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0)

/-!

## A. The isomorphism

-/

/-- For a positive mass, the Lie algebra isomorphism of the internal symmetries with the product
of the complex numbers and the ideal of internal symmetries with zero trace on the mass shell,
given by the mean charge at rest and the traceless part at rest. -/
def IsLorentzCovariant.internalSymmetryAlgebraEquivProd :
    internalSymmetryAlgebra S P U ≃ₗ⁅ℂ⁆ ℂ × tracelessInternalSymmetryIdeal S P U c m where
  toFun Q := (sectorMeanCharge (restMomentum c m) (Q : translationCentralizer S P),
    ⟨internalTracelessPart (restMomentum c m) Q,
      h.internalTracelessPart_mem_tracelessInternalSymmetryIdeal hΛ hm hr
        (restMomentum_mem_massShell hm)⟩)
  map_add' Q R := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [AddMemClass.coe_add, map_add, Prod.fst_add]
    · simp only [map_add, Prod.snd_add, LieSubmodule.coe_add]
  map_smul' a Q := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [SetLike.val_smul, map_smul, Prod.smul_fst, RingHom.id_apply]
    · simp only [map_smul, Prod.smul_snd, RingHom.id_apply, LieSubmodule.coe_smul]
  map_lie' {Q R} := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [LieAlgebra.Prod.bracket_apply, LieSubalgebra.coe_bracket, sectorMeanCharge_lie,
        LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    · simp only [LieAlgebra.Prod.bracket_apply, LieHom.map_lie]
      rfl
  invFun x := x.1 • (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) + x.2
  left_inv Q := smul_internalSymmetryAlgebraOne_add_internalTracelessPart
  right_inv x := by
    have h0 : sectorMeanCharge (restMomentum c m)
        (((x.2 : internalSymmetryAlgebra S P U)) : translationCentralizer S P) = 0 :=
      (h.mem_tracelessInternalSymmetryIdeal_iff_sectorMeanCharge_restMomentum hΛ hm hr).mp x.2.2
    dsimp only
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [AddMemClass.coe_add, map_add, SetLike.val_smul, map_smul,
        sectorMeanCharge_one hr, h0, smul_eq_mul, mul_one, add_zero]
    · simp only [map_add, map_smul, internalTracelessPart_internalSymmetryAlgebraOne hr,
        _root_.smul_zero, zero_add, (internalTracelessPart_eq_self_iff hr).mpr h0]

variable {Q : internalSymmetryAlgebra S P U}

lemma IsLorentzCovariant.internalSymmetryAlgebraEquivProd_apply_fst :
    (h.internalSymmetryAlgebraEquivProd hΛ hm hr Q).1 =
      sectorMeanCharge (restMomentum c m) (Q : translationCentralizer S P) := rfl

lemma IsLorentzCovariant.coe_internalSymmetryAlgebraEquivProd_apply_snd :
    ((h.internalSymmetryAlgebraEquivProd hΛ hm hr Q).2 : internalSymmetryAlgebra S P U) =
      internalTracelessPart (restMomentum c m) Q := rfl

lemma IsLorentzCovariant.internalSymmetryAlgebraEquivProd_symm_apply
    (x : ℂ × tracelessInternalSymmetryIdeal S P U c m) :
    (h.internalSymmetryAlgebraEquivProd hΛ hm hr).symm x =
      x.1 • (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) + x.2 := rfl

/-!

## B. The identity and the ideal

-/

/-- For a positive mass, the identity generator has mean charge one at rest and no traceless
part. -/
lemma IsLorentzCovariant.internalSymmetryAlgebraEquivProd_internalSymmetryAlgebraOne :
    h.internalSymmetryAlgebraEquivProd (S := S) hΛ hm hr internalSymmetryAlgebraOne = (1, 0) :=
  Prod.ext (sectorMeanCharge_one hr)
    (Subtype.ext (internalTracelessPart_internalSymmetryAlgebraOne hr))

/-- For a positive mass, an internal symmetry with zero trace on every sector of the mass shell
has mean charge zero at rest and is its own traceless part. -/
lemma IsLorentzCovariant.internalSymmetryAlgebraEquivProd_apply_of_mem
    (Q₀ : tracelessInternalSymmetryIdeal S P U c m) :
    h.internalSymmetryAlgebraEquivProd hΛ hm hr Q₀ = (0, Q₀) :=
  (h.internalSymmetryAlgebraEquivProd hΛ hm hr).eq_symm_apply.mp (by
    rw [internalSymmetryAlgebraEquivProd_symm_apply, zero_smul, zero_add])

end PairChannel
