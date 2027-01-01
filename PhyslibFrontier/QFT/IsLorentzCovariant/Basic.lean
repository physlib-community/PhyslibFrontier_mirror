/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.Basic
public import PhyslibFrontier.QFT.PairChannel.Transform
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# Lorentz covariance of one-particle momentum

## i. Overview

A group acts on momenta through Lorentz transformations and on states through
complex linear equivalences. Keeping the two actions separate allows rotations
in a covering group to act nontrivially on spin even when they fix all momenta.
We use the active convention: a state of momentum `p` acquires momentum `Λ g • p`
under the one-particle action `U g` of a group element `g`.

We relate the operator transformation law to sharp momentum sectors.
No assumption of a single state per momentum is needed.
When the action also preserves scattering, it acts by conjugation on the additive
symmetries that commute with translations.

## ii. Key results

- `PairChannel.IsLorentzCovariant` : the vector transformation law for momentum.
- `PairChannel.IsLorentzCovariant.map_momentumSector` : transport of whole sectors.
- `PairChannel.IsLorentzCovariant.finrank_momentumSector_eq_of_mem_massShell` : every sector of
  a massive shell has as many states as the sector at rest.
- `PairChannel.IsLorentzCovariant.conj_mem_translationCentralizer_iff` : invariance
  of the translation centralizer.
- `PairChannel.isLorentzCovariant_iff_transform` : external state criterion for covariance.

## iii. Table of contents

- A. Transformation law and sharp momentum sectors
- B. Scattering symmetries
- C. Lorentz transformations of external states

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 2](https://doi.org/10.1017/CBO9781139644167.004), §2.5, one-particle states
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct Lorentz.Vector

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable (P : Fin 1 ⊕ Fin d → Module.End ℂ H)
variable (Λ : G →* LorentzGroup d) (U : G →* (H ≃ₗ[ℂ] H))

/-!

## A. Transformation law and sharp momentum sectors

-/

/-- The momentum operators `P` transform as a Lorentz vector under the state action
`U` covering the Lorentz action `Λ`. -/
def IsLorentzCovariant : Prop :=
  ∀ g i, (U g).symm.conj (P i) = ∑ j, ((Λ g).1 i j : ℂ) • P j

variable {P Λ U} {p : Lorentz.Vector d} {v : H}

/-- A Lorentz transformation takes a sharp state to the sector of its transformed
momentum. -/
lemma IsLorentzCovariant.mem_momentumSector (h : IsLorentzCovariant P Λ U) (g : G)
    (hv : v ∈ momentumSector P p) : U g v ∈ momentumSector P (Λ g • p) := by
  intro i
  have he := (LinearMap.congr_fun (h g i) v).trans (momentumSector_sum_apply hv (Λ g) i)
  simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, map_smul] using congrArg (U g) he

/-- A group element whose Lorentz transformation fixes a momentum maps the sector of that
momentum into itself. -/
lemma IsLorentzCovariant.mem_momentumSector_of_mem_comap_stabilizer
    (h : IsLorentzCovariant P Λ U) {g : G}
    (hg : g ∈ (MulAction.stabilizer (LorentzGroup d) p).comap Λ)
    (hv : v ∈ momentumSector P p) : U g v ∈ momentumSector P p := by
  simpa only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff.mp hg] using
    h.mem_momentumSector g hv

/-- A Lorentz transformation maps each momentum sector onto the entire sector at
the transformed momentum. -/
lemma IsLorentzCovariant.map_momentumSector (h : IsLorentzCovariant P Λ U) (g : G)
    (p : Lorentz.Vector d) :
    (momentumSector P p).map (U g).toLinearMap = momentumSector P (Λ g • p) := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact h.mem_momentumSector g hw
  · intro hv
    refine ⟨U g⁻¹ v, ?_, ?_⟩
    · simpa using h.mem_momentumSector g⁻¹ hv
    · simp

/-- The multiplicity of a sharp momentum is constant along its orbit
under the given Lorentz action. -/
lemma IsLorentzCovariant.rank_momentumSector (h : IsLorentzCovariant P Λ U) (g : G)
    (p : Lorentz.Vector d) :
    Module.rank ℂ (momentumSector P p) = Module.rank ℂ (momentumSector P (Λ g • p)) :=
  ((U g).ofSubmodules _ _ (h.map_momentumSector g p)).rank_eq

/-- The number of sharp states of a momentum is the same at every Lorentz-transformed
momentum. -/
lemma IsLorentzCovariant.finrank_momentumSector_smul (h : IsLorentzCovariant P Λ U) (g : G)
    (p : Lorentz.Vector d) :
    Module.finrank ℂ (momentumSector P (Λ g • p)) = Module.finrank ℂ (momentumSector P p) :=
  ((U g).ofSubmodules _ _ (h.map_momentumSector g p)).finrank_eq.symm

/-- For a positive mass, when the group acts through every proper orthochronous Lorentz
transformation, every sector of the mass shell has as many sharp states as the sector of the
particle at rest. -/
lemma IsLorentzCovariant.finrank_momentumSector_eq_of_mem_massShell
    (h : IsLorentzCovariant P Λ U) {c : SpeedOfLight} {m : ℝ}
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hp : p ∈ Lorentz.Vector.massShell c m) :
    Module.finrank ℂ (momentumSector P p) =
      Module.finrank ℂ (momentumSector P (Lorentz.Vector.restMomentum c m)) := by
  obtain ⟨g, rfl⟩ := Lorentz.Vector.exists_smul_restMomentum_eq_of_restricted_le_range hΛ hm hp
  exact h.finrank_momentumSector_smul g _

/-!

## B. Scattering symmetries

-/

lemma IsLorentzCovariant.conj_mem_span (h : IsLorentzCovariant P Λ U) (g : G)
    (i : Fin 1 ⊕ Fin d) : (U g).symm.conj (P i) ∈ Submodule.span ℂ (Set.range P) := by
  rw [h g i]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j))

/-- A Lorentz transformation preserving pair scattering preserves the translation
centralizer under conjugation. -/
lemma IsLorentzCovariant.conj_mem_translationCentralizer_iff (h : IsLorentzCovariant P Λ U)
    {S : Module.End ℂ (H ⊗[ℂ] H)} {g : G} (hs : U g ∈ symmetryGroup S)
    {Q : Module.End ℂ H} :
    (U g).conj Q ∈ translationCentralizer S P ↔ Q ∈ translationCentralizer S P := by
  refine PairChannel.conj_mem_translationCentralizer_iff hs ?_ (h.conj_mem_span g)
  intro i
  simpa only [map_inv, show (U g)⁻¹ = (U g).symm from rfl, LinearEquiv.symm_symm] using
     h.conj_mem_span g⁻¹ i

/-!

## C. Lorentz transformations of external states

-/

variable {V : Type*} {C : PairChannel V H} {k : V → Lorentz.Vector d}

/-- The transformed incoming and outgoing states carry Lorentz-transformed momenta. -/
lemma IsLorentzCovariant.transform (h : IsLorentzCovariant P Λ U)
    (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i)) (g : G) (i : Fin 1 ⊕ Fin d) :
    (C.transform (U g)).IsDiagonal (P i) (fun a => (Λ g • k a) i) where
  onKet a := h.mem_momentumSector g (ket_mem_momentumSector hk a) i
  onBra a w := by
    have he := congrArg (C.bra a) (LinearMap.congr_fun (h g i) ((U g).symm w))
    simpa [transform_bra_apply, LinearMap.sum_apply, fun j => (hk j).onBra,
      Lorentz.Vector.smul_eq_sum, add_mul, Finset.sum_mul, mul_assoc] using he

/-- For spanning sharp incoming states, the transformation law for external momenta
is equivalent to Lorentz covariance of the momentum operators. -/
lemma isLorentzCovariant_iff_transform (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i))
    (hin : Submodule.span ℂ (Set.range C.ket) = ⊤) :
    IsLorentzCovariant P Λ U ↔ ∀ g i,
      (C.transform (U g)).IsDiagonal (P i) (fun a => (Λ g • k a) i) := by
  refine ⟨fun h => h.transform hk, fun ht g i => ?_⟩
  apply LinearMap.ext_on hin
  rintro _ ⟨a, rfl⟩
  rw [momentumSector_sum_apply (ket_mem_momentumSector hk a)]
  simpa only [transform_ket, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    map_smul, LinearEquiv.symm_apply_apply] using congrArg (U g).symm ((ht g i).onKet a)

/-- A Lorentz transformation has no matrix element to an outgoing state with
momentum different from the transformed incoming momentum. -/
lemma IsLorentzCovariant.bra_apply_eq_zero (h : IsLorentzCovariant P Λ U)
    (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i)) {g : G} {a b : V}
    (hne : k b ≠ Λ g • k a) : C.bra b (U g (C.ket a)) = 0 :=
  bra_eq_zero_of_mem_momentumSector hk (h.mem_momentumSector g (ket_mem_momentumSector hk a)) hne

/-- A Lorentz transformation cannot mix sharp states of different invariant mass squared. -/
lemma IsLorentzCovariant.bra_apply_eq_zero_of_minkowskiProduct_self_ne
    (h : IsLorentzCovariant P Λ U)
    (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i)) (g : G) {a b : V}
    (hne : ⟪k b, k b⟫ₘ ≠ ⟪k a, k a⟫ₘ) : C.bra b (U g (C.ket a)) = 0 := by
  apply h.bra_apply_eq_zero hk
  intro he
  exact hne (by rw [he, Lorentz.Vector.minkowskiProduct_invariant])

end PairChannel
