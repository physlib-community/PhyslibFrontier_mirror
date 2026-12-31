/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.Basic
/-!

# Symmetries commuting with translations on a momentum sector

## i. Overview

An additive scattering symmetry commuting with the momentum operators maps each sharp
momentum sector into itself. Its restriction `sectorAction p Q` to the sector at momentum `p`
is the operator Weinberg writes as `b(p)`. When the momentum has finite multiplicity this is a
finite matrix. Restricting to a sector preserves commutators. A conserved momentum component
acts on its sector as multiplication by that component of the momentum.

On two-particle states with sharp momenta `p` and `k` the total charge of `Q` acts as
`sectorAction p Q ⊗ 1 + 1 ⊗ sectorAction k Q`. When the sharp incoming states span the
one-particle space, a symmetry is fixed by its restrictions to the sectors of the incoming
momenta. On a momentum carrying a single state, every such restriction is a number.

## ii. Key results

- `PairChannel.sectorAction` : the restriction to a sector as a Lie algebra homomorphism.
- `PairChannel.totalCharge_comp_map_subtype` : the action on pairs of sharp states.
- `PairChannel.eq_of_sectorAction_eq` : a symmetry is fixed by its restrictions to the
  incoming sectors.
- `PairChannel.exists_sectorAction_eq_smul_one` : the restriction to a nondegenerate sector
  is a number.

## iii. Table of contents

- A. Restriction to a momentum sector
- B. Pairs of sharp states
- C. Determination by the incoming sectors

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

/-!

## B. Pairs of sharp states

-/

/-- On two-particle states with sharp momenta `p` and `k`, a symmetry commuting with
translations acts on each particle through its operator on that particle's momentum sector. -/
lemma totalCharge_comp_map_subtype (Q : translationCentralizer S P) :
    totalCharge (Q : Module.End ℂ H) ∘ₗ
        TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype =
      TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype ∘ₗ
        (TensorProduct.map (sectorAction p Q) LinearMap.id +
          TensorProduct.map LinearMap.id (sectorAction k Q)) := by
  apply TensorProduct.ext'
  intro u v
  simp [totalCharge_tmul]

/-!

## C. Determination by the incoming sectors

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

end PairChannel
