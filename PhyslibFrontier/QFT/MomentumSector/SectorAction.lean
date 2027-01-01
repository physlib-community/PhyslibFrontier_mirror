/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace
/-!

# Symmetries commuting with translations on a momentum sector

## i. Overview

An additive scattering symmetry commuting with the momentum operators maps each sharp
momentum sector into itself. Its restriction `sectorAction p Q` to the sector at momentum `p`
is the operator Weinberg writes as `b(p)`. When the momentum has finite multiplicity this is a
finite matrix. Restricting to a sector preserves commutators. A conserved momentum component
acts on its sector as multiplication by that component of the momentum.

When the sharp incoming states span the one-particle space, a symmetry is fixed by its
restrictions to the sectors of the incoming momenta. On a momentum carrying a single state,
every such restriction is a number.

When the one-particle states carry an inner product, a Hermitian symmetry acts on each sector as
a Hermitian matrix, as Weinberg's `b(p)` does.

## ii. Key results

- `PairChannel.sectorAction` : the restriction to a sector as a Lie algebra homomorphism.
- `PairChannel.eq_of_sectorAction_eq` : a symmetry is fixed by its restrictions to the
  incoming sectors.
- `PairChannel.exists_sectorAction_eq_smul_one` : the restriction to a nondegenerate sector
  is a number.
- `PairChannel.isSymmetric_sectorAction` : a Hermitian symmetry acts on each sector as a
  Hermitian operator.
- `PairChannel.trace_sectorAction_mul_eq_sum_inner` : the trace of the product of two actions
  as a sum of overlaps on an orthonormal basis.

## iii. Table of contents

- A. Restriction to a momentum sector
- B. Determination by the incoming sectors
- C. Hermitian symmetries

## iv. References

* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum [ref: mandula2015_scholarpedia].
* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebraic

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}

/-!

## A. Restriction to a momentum sector

-/

/-- The operator by which a scattering symmetry commuting with the momentum operators `P`
acts on the sharp states of momentum `p`. -/
def sectorAction (p : Lorentz.Vector d) :
    translationCentralizer S P →ₗ⁅ℂ⁆ Module.End ℂ (momentumSector P p) where
  toFun Q := (Q : Module.End ℂ H).restrict (mapsTo_momentumSector Q.2 p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {Q R} := by
    ext v
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      Submodule.coe_sub]
    rfl

variable {p k : Lorentz.Vector d} {Q R : translationCentralizer S P}

@[simp]
lemma coe_sectorAction_apply (v : momentumSector P p) :
    (sectorAction p Q v : H) = (Q : Module.End ℂ H) v := rfl

/-- A conserved momentum component acts on each sharp momentum sector as multiplication by
the same component of that momentum. -/
lemma sectorAction_momentum {i : Fin 1 ⊕ Fin d} (hP : P i ∈ translationCentralizer S P) :
    sectorAction p ⟨P i, hP⟩ = (p i : ℂ) • 1 := by
  ext v
  exact mem_momentumSector.mp v.2 i

/-- The identity generator acts as the identity on each sharp momentum sector. -/
lemma sectorAction_one :
    sectorAction p (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) = 1 := by
  ext v
  rfl

/-!

## B. Determination by the incoming sectors

-/

variable {V : Type*} {C : PairChannel V H} {kv : V → Lorentz.Vector d}

/-- For spanning sharp incoming states, two symmetries commuting with translations are equal
when they act in the same way on the sector of each incoming momentum. -/
lemma eq_of_sectorAction_eq (hk : ∀ i, C.IsDiagonal (P i) (fun a => kv a i))
    (hin : Submodule.span ℂ (Set.range C.ket) = ⊤)
    (h : ∀ a, sectorAction (kv a) Q = sectorAction (kv a) R) : Q = R := by
  apply Subtype.ext
  apply LinearMap.ext_on hin
  rintro _ ⟨a, rfl⟩
  simpa using congrArg (fun f => (f ⟨C.ket a, ket_mem_momentumSector hk a⟩ : H)) (h a)

/-- On a momentum carrying a single state, every symmetry commuting with translations acts
as multiplication by a number. -/
lemma exists_sectorAction_eq_smul_one (hr : Module.finrank ℂ (momentumSector P p) = 1)
    (Q : translationCentralizer S P) : ∃ c : ℂ, sectorAction p Q = c • 1 := by
  obtain ⟨c, hc, -⟩ := (sectorAction p Q).existsUnique_eq_smul_id_of_finrank_eq_one hr
  exact ⟨c, hc⟩

end Algebraic

/-!

## C. Hermitian symmetries

-/

section Hermitian

variable {H : Type*}
variable? [InnerProductOneParticleSpace H] => [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {d : ℕ} {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {p : Lorentz.Vector d} {Q R : translationCentralizer S P}

open scoped InnerProductSpace

/-- A Hermitian symmetry commuting with translations acts as a Hermitian operator on the sharp
states of each momentum. -/
lemma isSymmetric_sectorAction (hQ : (Q : Module.End ℂ H).IsSymmetric) (p : Lorentz.Vector d) :
    (sectorAction p Q).IsSymmetric :=
  fun v w => hQ v w

/-- The trace of the product of the actions of a Hermitian symmetry and of another symmetry on
the sharp states of a momentum is the sum of the overlaps of their actions on an orthonormal
basis of these states. -/
lemma trace_sectorAction_mul_eq_sum_inner (hQ : (Q : Module.End ℂ H).IsSymmetric) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ (momentumSector P p)) :
    LinearMap.trace ℂ _ (sectorAction p Q * sectorAction p R) =
      ∑ i, ⟪sectorAction p Q (b i), sectorAction p R (b i)⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => (isSymmetric_sectorAction hQ p (b i) _).symm

end Hermitian

end PairChannel
