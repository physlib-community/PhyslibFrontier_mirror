/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.SectorProjection
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.IsCollisionInvariant.Linear
/-!

# Scattering between pairs of sharp momentum sectors

## i. Overview

We assume that the sharp momentum states span the one-particle space. The two-particle
scattering operator `S` then has a block from the pairs with sharp momenta `p` and `k` to the
pairs with sharp momenta `p'` and `k'`. It sends a sharp incoming pair to the component of the
scattered state at the outgoing momenta. These blocks are the scattering matrix elements
between sharp momenta that Weinberg works with, keeping the spin and species labels as a
matrix. The blocks determine `S`, and the matrix elements between sharp external states are
read off from them.

A symmetry commuting with translations acts on each pair of sectors through
`pairSectorAction p k Q`. Since it commutes with scattering, every block intertwines its
action on the incoming pair with its action on the outgoing pair. An invertible block makes
the two actions similar. For conserved momentum components this gives momentum conservation in
each block. For a symmetry acting on each
sector as a number, a nonzero block conserves the sum of the two numbers. This is the
condition on elastic scattering from which the Coleman–Mandula theorem constrains these
numbers along a mass shell.

Conversely, the total charge of any operator commuting with the momentum operators acts on
each pair of sectors through its diagonal block. Such an operator is a symmetry of scattering
exactly when this action intertwines every block. So the symmetries commuting with
translations can be found block by block.

On a mass shell whose four-momenta each carry a single state, a symmetry commuting with
translations acts as a number on each sector. When no block of elastic scattering on the shell
vanishes, these numbers form a collision invariant on the shell.

Take two or more space dimensions and a nonzero mass, with every sharp momentum of a state on the
mass shell. If these numbers are continuous on the shell, they are a linear function of the
momentum plus a constant. The symmetry is then a combination of the momentum operators and the
identity. This is the conclusion of the Coleman–Mandula theorem for symmetries that commute with
the momentum operators and act on each sector as a number.

## ii. Key results

- `PairChannel.sectorBlock` : the block of scattering between pairs of sharp momenta.
- `PairChannel.ext_sectorBlock` : the blocks determine the scattering operator.
- `PairChannel.matrixElement_eq_outgoing_sectorBlock` : matrix elements from the blocks.
- `PairChannel.pairSectorAction_comp_sectorBlock` : symmetries commuting with translations
  intertwine every block.
- `PairChannel.pairSectorAction_eq_conj_of_bijective` : an invertible block makes the actions
  on the incoming and outgoing pairs similar.
- `PairChannel.sectorBlock_eq_zero_of_add_ne` : momentum conservation in each block.
- `PairChannel.add_eq_add_of_sectorBlock_ne_zero` : conservation of a charge acting on each
  sector as a number.
- `PairChannel.mem_translationCentralizer_iff_sectorBlock` : an operator commuting with the
  momenta is a symmetry exactly when it intertwines every block.
- `PairChannel.exists_isCollisionInvariant_sectorAction_eq_smul_one` : on a nondegenerate mass
  shell, a symmetry commuting with translations acts through a collision invariant.
- `PairChannel.exists_eq_sum_smul_momentum_add_smul_one` : when every sharp momentum is on one
  massive shell and no elastic block on it vanishes, a symmetry commuting with translations and
  acting on each sector by a number continuous on the shell is a combination of the momentum
  operators and the identity.

## iii. Table of contents

- A. Blocks of the scattering operator
- B. Symmetries commuting with translations
- C. Operators commuting with the momenta
- D. Charges on a mass shell

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum in elastic scattering
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}

/-!

## A. Blocks of the scattering operator

-/

/-- The block of the two-particle scattering operator `S` from the pairs with sharp momenta
`p` and `k` to the pairs with sharp momenta `p'` and `k'`, when the sharp momentum states span
the one-particle space. -/
def sectorBlock (ht : ⨆ p, momentumSector P p = ⊤) (S : Module.End ℂ (H ⊗[ℂ] H))
    (p k p' k' : Lorentz.Vector d) :
    momentumSector P p ⊗[ℂ] momentumSector P k →ₗ[ℂ]
      momentumSector P p' ⊗[ℂ] momentumSector P k' :=
  TensorProduct.map (sectorProjection ht p') (sectorProjection ht k') ∘ₗ S ∘ₗ
    TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype

variable (ht : ⨆ p, momentumSector P p = ⊤) {S : Module.End ℂ (H ⊗[ℂ] H)}
variable {p k p' k' : Lorentz.Vector d}

lemma sectorBlock_tmul (u : momentumSector P p) (v : momentumSector P k) :
    sectorBlock ht S p k p' k' (u ⊗ₜ[ℂ] v) =
      TensorProduct.map (sectorProjection ht p') (sectorProjection ht k')
        (S ((u : H) ⊗ₜ[ℂ] (v : H))) := rfl

/-- Two-particle scattering operators with the same blocks between all pairs of sharp momenta
are equal. -/
lemma ext_sectorBlock {S' : Module.End ℂ (H ⊗[ℂ] H)}
    (h : ∀ p k p' k', sectorBlock ht S p k p' k' = sectorBlock ht S' p k p' k') : S = S' := by
  apply TensorProduct.ext
  refine ext_of_iSup_momentumSector_eq_top ht fun p u hu => ?_
  refine ext_of_iSup_momentumSector_eq_top ht fun k v hv => ?_
  refine ext_map_sectorProjection ht fun p' k' => ?_
  simpa [sectorBlock_tmul] using
    LinearMap.congr_fun (h p k p' k') (⟨u, hu⟩ ⊗ₜ[ℂ] ⟨v, hv⟩)

variable {V : Type*} {C : PairChannel V H} {kv : V → Lorentz.Vector d}

/-- The scattering matrix element between sharp incoming and outgoing pairs is read off from
the block of scattering between their momenta. -/
lemma matrixElement_eq_outgoing_sectorBlock (hk : ∀ i, C.IsDiagonal (P i) (fun a => kv a i))
    (a a' b b' : V) :
    C.matrixElement S a a' b b' = C.outgoing b b'
      (TensorProduct.map (momentumSector P (kv b)).subtype (momentumSector P (kv b')).subtype
        (sectorBlock ht S (kv a) (kv a') (kv b) (kv b')
          (⟨C.ket a, ket_mem_momentumSector hk a⟩ ⊗ₜ[ℂ]
            ⟨C.ket a', ket_mem_momentumSector hk a'⟩))) := by
  have h : C.outgoing b b' ∘ₗ
      TensorProduct.map (momentumSector P (kv b)).subtype (momentumSector P (kv b')).subtype ∘ₗ
        TensorProduct.map (sectorProjection ht (kv b)) (sectorProjection ht (kv b')) =
      C.outgoing b b' := by
    apply TensorProduct.ext'
    intro u v
    simp [outgoing_tmul, bra_sectorProjection ht hk]
  exact (LinearMap.congr_fun h (S (C.incoming a a'))).symm

/-!

## B. Symmetries commuting with translations

-/

/-- Every block of scattering between pairs of sharp momenta intertwines the action of a
symmetry commuting with translations on the incoming pair with its action on the outgoing
pair. -/
lemma pairSectorAction_comp_sectorBlock (Q : translationCentralizer S P) :
    pairSectorAction p' k' Q ∘ₗ sectorBlock ht S p k p' k' =
      sectorBlock ht S p k p' k' ∘ₗ pairSectorAction p k Q := by
  refine LinearMap.ext fun x => ?_
  have h₁ := LinearMap.congr_fun (map_sectorProjection_comp_totalCharge ht Q p' k')
    (S (TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype x))
  have h₂ := LinearMap.congr_fun (translationCentralizer_le_symmetryAlgebra Q.2 :).eq
    (TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype x)
  have h₃ := LinearMap.congr_fun (totalCharge_comp_map_subtype (p := p) (k := k) Q) x
  simp only [LinearMap.comp_apply, mul_apply_eq_comp] at h₁ h₂ h₃
  simp only [sectorBlock, LinearMap.comp_apply]
  rw [← h₁, ← h₂, h₃]

/-- An invertible block of scattering between pairs of sharp momenta makes the action of a
symmetry commuting with translations on the outgoing pairs similar to its action on the incoming
pairs. -/
lemma pairSectorAction_eq_conj_of_bijective
    (hB : Function.Bijective (sectorBlock ht S p k p' k')) (Q : translationCentralizer S P) :
    pairSectorAction p' k' Q =
      (LinearEquiv.ofBijective _ hB).conj (pairSectorAction p k Q) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := hB.2 x
  have he := LinearMap.congr_fun (pairSectorAction_comp_sectorBlock ht (p := p) (k := k)
    (p' := p') (k' := k') Q) y
  simp only [LinearMap.comp_apply] at he
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.ofBijective_symm_apply_apply,
    LinearEquiv.ofBijective_apply, he]

/-- An invertible block of scattering between pairs of sharp momenta relates pairs with the same
number of states. -/
lemma finrank_mul_eq_of_bijective (hB : Function.Bijective (sectorBlock ht S p k p' k')) :
    Module.finrank ℂ (momentumSector P p') * Module.finrank ℂ (momentumSector P k') =
      Module.finrank ℂ (momentumSector P p) * Module.finrank ℂ (momentumSector P k) := by
  rw [← Module.finrank_tensorProduct, ← Module.finrank_tensorProduct]
  exact (LinearEquiv.ofBijective _ hB).finrank_eq.symm

/-- A symmetry commuting with translations and acting on each sharp momentum sector as a
number conserves the sum of these numbers in every nonzero block of scattering. -/
lemma add_eq_add_of_sectorBlock_ne_zero (Q : translationCentralizer S P) {c₁ c₂ c₃ c₄ : ℂ}
    (h₁ : sectorAction p Q = c₁ • 1) (h₂ : sectorAction k Q = c₂ • 1)
    (h₃ : sectorAction p' Q = c₃ • 1) (h₄ : sectorAction k' Q = c₄ • 1)
    (hB : sectorBlock ht S p k p' k' ≠ 0) : c₁ + c₂ = c₃ + c₄ := by
  have he := pairSectorAction_comp_sectorBlock ht (p := p) (k := k) (p' := p') (k' := k') Q
  rw [pairSectorAction_eq_smul_one h₁ h₂, pairSectorAction_eq_smul_one h₃ h₄,
    LinearMap.smul_comp, LinearMap.comp_smul, Module.End.one_eq_id, LinearMap.id_comp,
    Module.End.one_eq_id, LinearMap.comp_id] at he
  obtain ⟨x, hx⟩ : ∃ x, sectorBlock ht S p k p' k' x ≠ 0 := by
    by_contra! h
    exact hB (LinearMap.ext h)
  exact (smul_left_injective ℂ hx (LinearMap.congr_fun he x)).symm

/-- A block of scattering vanishes when one conserved momentum component of the incoming pair
differs from that of the outgoing pair. -/
lemma sectorBlock_eq_zero_of_ne {i : Fin 1 ⊕ Fin d} (hP : P i ∈ translationCentralizer S P)
    (hne : (p + k) i ≠ (p' + k') i) : sectorBlock ht S p k p' k' = 0 := by
  by_contra hB
  have he := add_eq_add_of_sectorBlock_ne_zero ht ⟨P i, hP⟩ (sectorAction_momentum hP)
    (sectorAction_momentum hP) (sectorAction_momentum hP) (sectorAction_momentum hP) hB
  exact hne (by simpa using (by exact_mod_cast he : p i + k i = p' i + k' i))

/-- When the momentum operators are conserved and commute, scattering has no block between
pairs of sharp momenta with different total momenta. -/
lemma sectorBlock_eq_zero_of_add_ne (hP : ∀ i, P i ∈ translationCentralizer S P)
    (hne : p + k ≠ p' + k') : sectorBlock ht S p k p' k' = 0 := by
  by_contra hB
  exact hne (by
    ext i
    by_contra hi
    exact hB (sectorBlock_eq_zero_of_ne ht (hP i) hi))

/-!

## C. Operators commuting with the momenta

-/

variable {Q : Module.End ℂ H}

/-- On two-particle states with sharp momenta, the total charge of an operator preserving every
sharp momentum sector acts through its own diagonal block. -/
lemma totalCharge_comp_map_subtype_of_mapsTo
    (hQ : ∀ q, Set.MapsTo Q (momentumSector P q) (momentumSector P q)) :
    totalCharge Q ∘ₗ
        TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype =
      TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype ∘ₗ
        sectorBlock ht (totalCharge Q) p k p k := by
  apply TensorProduct.ext'
  intro u v
  simp [sectorBlock_tmul, totalCharge_tmul, sectorProjection_apply_of_mem ht (hQ p u.2),
    sectorProjection_apply_of_mem ht (hQ k v.2)]

/-- Projecting onto sharp momenta after the total charge of an operator preserving every sharp
momentum sector acts is the same as letting its diagonal block act on the projected pair. -/
lemma map_sectorProjection_comp_totalCharge_of_mapsTo
    (hQ : ∀ q, Set.MapsTo Q (momentumSector P q) (momentumSector P q)) :
    TensorProduct.map (sectorProjection ht p) (sectorProjection ht k) ∘ₗ totalCharge Q =
      sectorBlock ht (totalCharge Q) p k p k ∘ₗ
        TensorProduct.map (sectorProjection ht p) (sectorProjection ht k) := by
  apply TensorProduct.ext'
  intro u v
  have hp := LinearMap.congr_fun (sectorProjection_comp_of_mapsTo ht (p := p) hQ) u
  have hk := LinearMap.congr_fun (sectorProjection_comp_of_mapsTo ht (p := k) hQ) v
  simp only [LinearMap.comp_apply] at hp hk
  simp [sectorBlock_tmul, totalCharge_tmul, hp, hk,
    sectorProjection_apply_of_mem ht (hQ p (sectorProjection ht p u).2),
    sectorProjection_apply_of_mem ht (hQ k (sectorProjection ht k v).2)]
  rfl

/-- Each block of scattering after the total charge of an operator preserving every sharp
momentum sector is the block of scattering after the total charge's diagonal block on the
incoming pair. -/
lemma sectorBlock_mul_totalCharge
    (hQ : ∀ q, Set.MapsTo Q (momentumSector P q) (momentumSector P q)) :
    sectorBlock ht (S * totalCharge Q) p k p' k' =
      sectorBlock ht S p k p' k' ∘ₗ sectorBlock ht (totalCharge Q) p k p k := by
  conv_lhs => rw [sectorBlock, Module.End.mul_eq_comp, LinearMap.comp_assoc,
    totalCharge_comp_map_subtype_of_mapsTo ht hQ]
  simp only [sectorBlock, LinearMap.comp_assoc]

/-- Each block of the total charge of an operator preserving every sharp momentum sector
applied after scattering is the block of scattering followed by the total charge's diagonal
block on the outgoing pair. -/
lemma sectorBlock_totalCharge_mul
    (hQ : ∀ q, Set.MapsTo Q (momentumSector P q) (momentumSector P q)) :
    sectorBlock ht (totalCharge Q * S) p k p' k' =
      sectorBlock ht (totalCharge Q) p' k' p' k' ∘ₗ sectorBlock ht S p k p' k' := by
  conv_lhs => rw [sectorBlock, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, map_sectorProjection_comp_totalCharge_of_mapsTo ht hQ]
  simp only [sectorBlock, LinearMap.comp_assoc]

/-- The diagonal block of the total charge of a symmetry commuting with translations is its
action on pairs of sharp momentum states. -/
lemma sectorBlock_totalCharge (Q : translationCentralizer S P) :
    sectorBlock ht (totalCharge (Q : Module.End ℂ H)) p k p k = pairSectorAction p k Q := by
  apply TensorProduct.ext'
  intro u v
  simp [sectorBlock_tmul, totalCharge_tmul, pairSectorAction_tmul,
    sectorProjection_apply_of_mem ht (mapsTo_momentumSector Q.2 p u.2),
    sectorProjection_apply_of_mem ht (mapsTo_momentumSector Q.2 k v.2)]
  rfl

/-- An operator preserving every sharp momentum sector is an additive symmetry of scattering
exactly when its action on pairs of sharp momentum states intertwines every block of
scattering. -/
lemma mem_symmetryAlgebra_iff_sectorBlock
    (hQ : ∀ q, Set.MapsTo Q (momentumSector P q) (momentumSector P q)) :
    Q ∈ symmetryAlgebra S ↔ ∀ p k p' k',
      sectorBlock ht (totalCharge Q) p' k' p' k' ∘ₗ sectorBlock ht S p k p' k' =
        sectorBlock ht S p k p' k' ∘ₗ sectorBlock ht (totalCharge Q) p k p k := by
  rw [mem_symmetryAlgebra_iff, commute_iff_eq]
  refine ⟨fun h p k p' k' => ?_, fun h => ext_sectorBlock ht fun p k p' k' => ?_⟩
  · rw [← sectorBlock_mul_totalCharge ht hQ, ← sectorBlock_totalCharge_mul ht hQ, h]
  · rw [sectorBlock_mul_totalCharge ht hQ, sectorBlock_totalCharge_mul ht hQ, h]

/-- An operator commuting with the momentum operators is a symmetry commuting with
translations exactly when its action on pairs of sharp momentum states intertwines every block
of scattering. -/
lemma mem_translationCentralizer_iff_sectorBlock (hQ : ∀ i, Commute Q (P i)) :
    Q ∈ translationCentralizer S P ↔ ∀ p k p' k',
      sectorBlock ht (totalCharge Q) p' k' p' k' ∘ₗ sectorBlock ht S p k p' k' =
        sectorBlock ht S p k p' k' ∘ₗ sectorBlock ht (totalCharge Q) p k p k := by
  rw [mem_translationCentralizer, ← mem_symmetryAlgebra_iff_sectorBlock ht
    (mapsTo_momentumSector_of_commute hQ)]
  exact ⟨fun h => h.1, fun h => ⟨h, hQ⟩⟩

/-!

## D. Charges on a mass shell

-/

section MassShell

open Lorentz.Vector

/-- A symmetry commuting with translations, acting on each sharp momentum sector of a mass shell
as a number, gives a collision invariant on the shell when no block of elastic scattering on the
shell vanishes. -/
lemma isCollisionInvariant_of_sectorBlock_ne_zero (Q : translationCentralizer S P)
    {c : SpeedOfLight} {m : ℝ} {b : Lorentz.Vector d → ℂ}
    (hb : ∀ p ∈ massShell c m, sectorAction p Q = b p • 1)
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → sectorBlock ht S p k p' k' ≠ 0) :
    IsCollisionInvariant c m b := fun _ _ _ _ hp hk hp' hk' h =>
  add_eq_add_of_sectorBlock_ne_zero ht Q (hb _ hp) (hb _ hk) (hb _ hp') (hb _ hk')
    (hS hp hk hp' hk' h)

/-- When each four-momentum on a mass shell carries a single state and no block of elastic
scattering on the shell vanishes, every symmetry commuting with translations acts on the shell as
multiplication by a collision invariant. -/
lemma exists_isCollisionInvariant_sectorAction_eq_smul_one {c : SpeedOfLight} {m : ℝ}
    (hr : ∀ p ∈ massShell c m, Module.finrank ℂ (momentumSector P p) = 1)
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → sectorBlock ht S p k p' k' ≠ 0)
    (Q : translationCentralizer S P) :
    ∃ b : Lorentz.Vector d → ℂ, IsCollisionInvariant c m b ∧
      ∀ p ∈ massShell c m, sectorAction p Q = b p • 1 := by
  have h : ∀ p, ∃ z : ℂ, p ∈ massShell c m → sectorAction p Q = z • 1 := by
    intro p
    by_cases hp : p ∈ massShell c m
    · obtain ⟨z, hz⟩ := exists_sectorAction_eq_smul_one (hr p hp) Q
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose b hb using h
  exact ⟨b, isCollisionInvariant_of_sectorBlock_ne_zero ht Q hb hS, hb⟩

/-- In two or more space dimensions, when every sharp momentum of a state lies on one massive shell
and no block of elastic scattering on it vanishes, a symmetry commuting with translations that acts
on each sector as a number depending continuously on the four-momentum is a combination of the
momentum operators and the identity. -/
lemma exists_eq_sum_smul_momentum_add_smul_one {c : SpeedOfLight} {m : ℝ} (hm : m ≠ 0)
    (hd : 2 ≤ d) (hshell : ∀ p, momentumSector P p ≠ ⊥ → p ∈ massShell c m)
    (Q : translationCentralizer S P) {b : Lorentz.Vector d → ℂ}
    (hb : ∀ p ∈ massShell c m, sectorAction p Q = b p • 1)
    (hbc : ContinuousOn b (massShell c m))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → sectorBlock ht S p k p' k' ≠ 0) :
    ∃ a : Fin 1 ⊕ Fin d → ℂ, ∃ z : ℂ, (Q : Module.End ℂ H) = ∑ μ, a μ • P μ + z • 1 := by
  obtain ⟨f, z, hf⟩ :=
    (isCollisionInvariant_iff_exists_eq_continuousLinearMap_add_const hm hd hbc).mp
      (isCollisionInvariant_of_sectorBlock_ne_zero ht Q hb hS)
  refine ⟨fun μ => f (basis μ), z, ext_of_iSup_momentumSector_eq_top ht fun p v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hp := hshell p ((Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩)
  have hQ : (Q : Module.End ℂ H) v = b p • v := by
    have := congrArg Subtype.val (LinearMap.congr_fun (hb p hp) ⟨v, hv⟩)
    simpa using this
  have hfp : f p = ∑ μ, f (basis μ) * (p μ : ℂ) := by
    conv_lhs => rw [← basis.sum_repr p]
    simp only [map_sum, map_smul, basis_repr_apply, Complex.real_smul, mul_comm]
  simp only [hQ, hf p hp, hfp, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    mem_momentumSector.mp hv, smul_smul, one_apply_eq_self, _root_.add_smul,
    Finset.sum_smul]

end MassShell

end PairChannel
