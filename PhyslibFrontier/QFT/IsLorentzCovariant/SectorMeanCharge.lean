/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.IsLorentzCovariant.SectorEquiv
public import PhyslibFrontier.QFT.MomentumSector.SectorMeanCharge
/-!

# Lorentz covariance of the mean charge

## i. Overview

A symmetry `Q` commuting with the momentum operators acts on the sharp states of momentum `p`
through `sectorAction p Q` (Weinberg's `b(p)`). Its mean charge `sectorMeanCharge p Q` is the
trace of this action divided by the number of states. A Lorentz-covariant state action carries
the sharp states of `p` onto those of the transformed momentum. So the mean charge is carried
along with the momentum, as long as the symmetry is transformed too.

An internal symmetry commutes with the whole state action. Its mean charge is then the same at
every momentum of a Lorentz orbit. For a positive mass, when the group acts through every proper
orthochronous Lorentz transformation, the mass shell is a single orbit. So an internal symmetry
has the same mean charge on every sector of the shell. It is therefore a multiple of the
identity plus an internal symmetry with zero trace on every sector of the shell. This is the
abelian half of the Coleman–Mandula theorem for internal symmetries. It needs neither scattering
nor continuity. What is left is the part with zero trace, the semisimple part.

Now consider a general symmetry commuting with translations. Elastic scattering makes its mean
charge an affine function of the four-momentum on the mass shell. This is the Minkowski product of
a four-vector with the four-momentum plus a constant. An orthochronous Lorentz transformation
preserving scattering transforms this four-vector as a Lorentz vector and keeps the constant. A
transformation leaving the symmetry unchanged therefore fixes its four-vector.

## ii. Key results

- `PairChannel.IsLorentzCovariant.sectorMeanCharge_conj` : Lorentz covariance of the mean charge.
- `PairChannel.IsLorentzCovariant.sectorMeanCharge_smul_of_conj_eq` : an internal symmetry has
  the same mean charge along a Lorentz orbit.
- `PairChannel.IsLorentzCovariant.sectorMeanCharge_eq_of_mem_massShell` : an internal symmetry
  has the same mean charge on every sector of a massive shell.
- `PairChannel.IsLorentzCovariant.exists_eq_smul_one_add_of_conj_eq` : an internal symmetry is a
  multiple of the identity plus an internal symmetry with zero trace on every sector of the shell.
- `PairChannel.IsLorentzCovariant.sectorMeanCharge_conj_eq_minkowskiProduct_add` : the
  four-vector of an affine mean charge transforms as a Lorentz vector.
- `PairChannel.IsLorentzCovariant.smul_eq_of_conj_eq_of_sectorMeanCharge_eq_minkowskiProduct_add` :
  a Lorentz transformation leaving a symmetry unchanged fixes the four-vector of its mean charge.

## iii. Table of contents

- A. Lorentz covariance of the mean charge
- B. Internal symmetries
- C. Affine mean charges on a mass shell

## iv. References

* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the Lorentz transformation of the generators commuting with the momentum
  [ref: mandula2015_scholarpedia].
* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` and its abelian part
  [ref: weinberg2000_qft3].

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
variable {Λ : G →* LorentzGroup d} {U : G →* (H ≃ₗ[ℂ] H)}
variable (h : IsLorentzCovariant P Λ U) {p : Lorentz.Vector d}
include h

/-!

## A. Lorentz covariance of the mean charge

-/

/-- A Lorentz transformation preserving scattering gives the transformed symmetry, at the
transformed momentum, the mean charge of the original symmetry at the original momentum. -/
lemma IsLorentzCovariant.sectorMeanCharge_conj {g : G} (hs : U g ∈ symmetryGroup S)
    (Q : translationCentralizer S P) (p : Lorentz.Vector d) :
    sectorMeanCharge (Λ g • p)
        ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
      sectorMeanCharge p Q := by
  rw [sectorMeanCharge_apply, sectorMeanCharge_apply, h.sectorAction_conj hs,
    LinearMap.trace_conj', h.finrank_momentumSector_smul]

/-- The mean charge of a symmetry transformed by a Lorentz transformation preserving scattering
is the mean charge of the original symmetry at the inversely transformed momentum. -/
lemma IsLorentzCovariant.sectorMeanCharge_conj_apply {g : G} (hs : U g ∈ symmetryGroup S)
    (Q : translationCentralizer S P) (p : Lorentz.Vector d) :
    sectorMeanCharge p ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
      sectorMeanCharge (Λ g⁻¹ • p) Q := by
  rw [← h.sectorMeanCharge_conj hs Q (Λ g⁻¹ • p), smul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul]

/-- A little group element preserving scattering leaves the mean charge at the fixed momentum
unchanged when it transforms the symmetry. -/
lemma IsLorentzCovariant.sectorMeanCharge_conj_of_mem_comap_stabilizer
    (g : (MulAction.stabilizer (LorentzGroup d) p).comap Λ) (hs : U g.1 ∈ symmetryGroup S)
    (Q : translationCentralizer S P) :
    sectorMeanCharge p ⟨(U g.1).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
      sectorMeanCharge p Q := by
  have he := h.sectorMeanCharge_conj hs Q p
  rwa [MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp g.2)] at he

/-!

## B. Internal symmetries

-/

variable {Q : translationCentralizer S P}

/-- An internal symmetry has the same mean charge at two Lorentz-related momenta. -/
lemma IsLorentzCovariant.sectorMeanCharge_smul_of_conj_eq (g : G)
    (hQ : (U g).conj (Q : Module.End ℂ H) = Q) (p : Lorentz.Vector d) :
    sectorMeanCharge (Λ g • p) Q = sectorMeanCharge p Q := by
  rw [sectorMeanCharge_apply, sectorMeanCharge_apply, h.sectorAction_of_conj_eq g hQ,
    LinearMap.trace_conj', h.finrank_momentumSector_smul]

variable {c : SpeedOfLight} {m : ℝ}

/-- For a positive mass, when the group acts through every proper orthochronous Lorentz
transformation, an internal symmetry has the same mean charge on every sector of the mass shell
as on the particle at rest. -/
lemma IsLorentzCovariant.sectorMeanCharge_eq_of_mem_massShell
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hQ : ∀ g, (U g).conj (Q : Module.End ℂ H) = Q) (hp : p ∈ massShell c m) :
    sectorMeanCharge p Q = sectorMeanCharge (restMomentum c m) Q := by
  obtain ⟨g, rfl⟩ := exists_smul_restMomentum_eq_of_restricted_le_range hΛ hm hp
  exact h.sectorMeanCharge_smul_of_conj_eq g (hQ g) _

/-- For a positive mass, when the group acts through every proper orthochronous Lorentz
transformation, an internal symmetry commuting with translations is a multiple of the identity
plus an internal symmetry with zero trace on every sector of the mass shell. -/
lemma IsLorentzCovariant.exists_eq_smul_one_add_of_conj_eq
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0)
    (hQ : ∀ g, (U g).conj (Q : Module.End ℂ H) = Q) :
    ∃ z : ℂ, ∃ Q₀ : translationCentralizer S P,
      Q = z • (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) + Q₀ ∧
      (∀ g, (U g).conj (Q₀ : Module.End ℂ H) = Q₀) ∧
      ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q₀) = 0 := by
  set z := sectorMeanCharge (restMomentum c m) Q
  refine ⟨z, Q - z • (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P),
    (add_sub_cancel _ _).symm, fun g => ?_, fun p hp => ?_⟩
  · rw [AddSubgroupClass.coe_sub, SetLike.val_smul, map_sub, map_smul, hQ g]
    simp [Module.End.one_eq_id, LinearEquiv.conj_id]
  · have hp0 : Module.finrank ℂ (momentumSector P p) ≠ 0 :=
      (h.finrank_momentumSector_eq_of_mem_massShell hΛ hm hp).symm ▸ hr
    rw [trace_sectorAction_eq_zero_iff hp0, map_sub, map_smul, sectorMeanCharge_one hp0,
      h.sectorMeanCharge_eq_of_mem_massShell hΛ hm hQ hp, smul_eq_mul, mul_one, sub_self]

/-!

## C. Affine mean charges on a mass shell

-/

variable {a a' : Lorentz.Vector d} {b b' : ℝ}

/-- When the mean charge of a symmetry commuting with translations is an affine function of the
four-momentum on the mass shell, an orthochronous Lorentz transformation preserving scattering
gives the transformed symmetry the affine mean charge with the transformed four-vector and the
same constant. -/
lemma IsLorentzCovariant.sectorMeanCharge_conj_eq_minkowskiProduct_add {g : G}
    (hs : U g ∈ symmetryGroup S) (hg : LorentzGroup.IsOrthochronous (Λ g))
    (hQ : ∀ p ∈ massShell c m, sectorMeanCharge p Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ))
    (hp : p ∈ massShell c m) :
    sectorMeanCharge p ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
      ((⟪Λ g • a, p⟫ₘ + b : ℝ) : ℂ) := by
  rw [h.sectorMeanCharge_conj_apply hs, map_inv, hQ _ (inv_smul_mem_massShell hg hp),
    minkowskiProduct_inv_smul]

/-- For a nonzero mass in at least one space dimension, when a symmetry commuting with
translations and its transform under an orthochronous Lorentz transformation preserving
scattering have affine mean charges on the mass shell, the four-vector of the transformed mean
charge is the transformed four-vector and the two constants are equal. -/
lemma IsLorentzCovariant.eq_smul_and_eq_of_sectorMeanCharge_conj_eq_minkowskiProduct_add
    (hm : m ≠ 0) (hd : 1 ≤ d) {g : G} (hs : U g ∈ symmetryGroup S)
    (hg : LorentzGroup.IsOrthochronous (Λ g))
    (hQ : ∀ p ∈ massShell c m, sectorMeanCharge p Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ))
    (hQ' : ∀ p ∈ massShell c m,
      sectorMeanCharge p ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
        ((⟪a', p⟫ₘ + b' : ℝ) : ℂ)) :
    a' = Λ g • a ∧ b' = b :=
  eq_and_eq_of_forall_mem_massShell_minkowskiProduct_add_eq hm hd fun _ hp =>
    Complex.ofReal_injective <|
      (hQ' _ hp).symm.trans (h.sectorMeanCharge_conj_eq_minkowskiProduct_add hs hg hQ hp)

/-- For a nonzero mass in at least one space dimension, an orthochronous Lorentz transformation
leaving a symmetry commuting with translations unchanged also leaves unchanged the four-vector of
its mean charge, when this is an affine function of the four-momentum on the mass shell. -/
lemma IsLorentzCovariant.smul_eq_of_conj_eq_of_sectorMeanCharge_eq_minkowskiProduct_add
    (hm : m ≠ 0) (hd : 1 ≤ d) {g : G} (hg : LorentzGroup.IsOrthochronous (Λ g))
    (hQg : (U g).conj (Q : Module.End ℂ H) = Q)
    (hQ : ∀ p ∈ massShell c m, sectorMeanCharge p Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ)) :
    Λ g • a = a := by
  refine (eq_and_eq_of_forall_mem_massShell_minkowskiProduct_add_eq (c := c) (b := b) (b' := b)
    hm hd fun p hp => Complex.ofReal_injective ?_).1
  have he := h.sectorMeanCharge_smul_of_conj_eq g hQg ((Λ g)⁻¹ • p)
  rw [smul_inv_smul] at he
  rw [← hQ p hp, he, hQ _ (inv_smul_mem_massShell hg hp), minkowskiProduct_inv_smul]

end PairChannel
