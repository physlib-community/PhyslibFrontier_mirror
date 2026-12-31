/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# Sharp momentum sectors

## i. Overview

We work with simultaneous eigenstates of the one-particle translation generators.
A sector can contain multiple spin or species states. Its dimension measures the
multiplicity of a sharp momentum in this algebraic model. This is not a decomposition
of normalizable wave packets into Hilbert space eigenvectors.

Symmetries commuting with translations act within each sector. When every incoming momentum
carries a single state, every incoming state is an eigenstate of each such symmetry, and these
symmetries commute with each other. This is the abelian case of the Coleman–Mandula theorem.

## ii. Key results

- `PairChannel.momentumSector` : the joint eigenspace at a Lorentz momentum.
- `PairChannel.disjoint_momentumSector` : distinct momenta have disjoint sectors.
- `PairChannel.mapsTo_momentumSector` : symmetries commuting with translations act
  within sectors.
- `PairChannel.mem_translationCentralizer_iff_mapsTo_momentumSector` : sector criterion
  for translation commutation.
- `PairChannel.isLieAbelian_translationCentralizer` : nondegenerate incoming momenta give
  commuting symmetries.

## iii. Table of contents

- A. Joint eigenstates
- B. Scattering symmetries
- C. External states and momentum sectors

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 2](https://doi.org/10.1017/CBO9781139644167.004), §2.5, one-particle states
  [ref: weinberg1995_qft1].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} (P : Fin 1 ⊕ Fin d → Module.End ℂ H)

/-!

## A. Joint eigenstates

-/

/-- The one-particle states with sharp momentum `p`, together with the zero vector. -/
def momentumSector (p : Lorentz.Vector d) : Submodule ℂ H where
  carrier := {v | ∀ i, P i v = (p i : ℂ) • v}
  zero_mem' := by simp
  add_mem' hx hy i := by rw [map_add, hx i, hy i, smul_add]
  smul_mem' a x hx i := by rw [map_smul, hx i, smul_comm]

variable {P} {p q : Lorentz.Vector d} {v : H}

lemma mem_momentumSector : v ∈ momentumSector P p ↔
    ∀ i, P i v = (p i : ℂ) • v := Iff.rfl

lemma momentumSector_sum_apply (hv : v ∈ momentumSector P p) (L : LorentzGroup d)
    (i : Fin 1 ⊕ Fin d) :
    (∑ j, (L.1 i j : ℂ) • P j : Module.End ℂ H) v = ((L • p) i : ℂ) • v := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mem_momentumSector.mp hv,
    smul_smul, Lorentz.Vector.smul_eq_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_smul]

/-- A nonzero sharp state has a unique momentum. -/
lemma eq_of_mem_momentumSector (hp : v ∈ momentumSector P p)
    (hq : v ∈ momentumSector P q) (hv : v ≠ 0) : p = q := by
  ext i
  exact Complex.ofReal_injective (smul_left_injective ℂ hv ((hp i).symm.trans (hq i)))

/-- The only state common to two distinct momentum sectors is zero. -/
lemma disjoint_momentumSector (hne : p ≠ q) :
    Disjoint (momentumSector P p) (momentumSector P q) := by
  rw [Submodule.disjoint_def]
  intro v hp hq
  exact by_contra fun hv => hne (eq_of_mem_momentumSector hp hq hv)

/-!

## B. Scattering symmetries

-/

variable {S : Module.End ℂ (H ⊗[ℂ] H)} {Q : Module.End ℂ H}

/-- An additive scattering symmetry commuting with translations preserves every
sharp momentum sector. -/
lemma mapsTo_momentumSector (hQ : Q ∈ translationCentralizer S P) (p : Lorentz.Vector d) :
    Set.MapsTo Q (momentumSector P p) (momentumSector P p) := by
  intro v hv i
  simpa only [mul_apply_eq_comp, mem_momentumSector.mp hv i, map_smul] using
    LinearMap.congr_fun (hQ.2 i).eq.symm v

/-!

## C. External states and momentum sectors

-/

variable {V : Type*} {C : PairChannel V H} {k : V → Lorentz.Vector d}

lemma ket_mem_momentumSector (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i)) (a : V) :
    C.ket a ∈ momentumSector P (k a) := fun i => (hk i).onKet a

/-- A sharp outgoing bra annihilates every state of different momentum. -/
lemma bra_eq_zero_of_mem_momentumSector (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i))
    (hv : v ∈ momentumSector P p) {b : V} (hne : k b ≠ p) : C.bra b v = 0 := by
  by_contra h
  apply hne
  ext i
  have he := congrArg (C.bra b) (hv i)
  rw [(hk i).onBra, map_smul, smul_eq_mul] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ h he)

/-- For spanning sharp kets, preserving each momentum sector suffices for an additive
scattering symmetry to commute with translations. -/
lemma mem_translationCentralizer_iff_mapsTo_momentumSector
    (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i))
    (hin : Submodule.span ℂ (Set.range C.ket) = ⊤) (hs : Q ∈ symmetryAlgebra S) :
    Q ∈ translationCentralizer S P ↔
      ∀ p, Set.MapsTo Q (momentumSector P p) (momentumSector P p) := by
  refine ⟨mapsTo_momentumSector, fun h => ⟨hs, fun i => ?_⟩⟩
  rw [commute_iff_eq]
  apply LinearMap.ext_on hin
  rintro _ ⟨a, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, (hk i).onKet, map_smul]
  exact (mem_momentumSector.mp (h _ (ket_mem_momentumSector hk a)) i).symm

/-- An incoming state whose momentum carries a single state is an eigenstate of every
symmetry commuting with translations. -/
lemma exists_apply_ket_eq_smul (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i)) {a : V}
    (hr : Module.finrank ℂ (momentumSector P (k a)) = 1) (Q : translationCentralizer S P) :
    ∃ c : ℂ, (Q : Module.End ℂ H) (C.ket a) = c • C.ket a := by
  obtain ⟨c, hc, -⟩ := ((Q : Module.End ℂ H).restrict
    (mapsTo_momentumSector Q.2 (k a))).existsUnique_eq_smul_id_of_finrank_eq_one hr
  refine ⟨c, ?_⟩
  exact congrArg (fun f => (f ⟨C.ket a, ket_mem_momentumSector hk a⟩ : H)) hc

/-- If the sharp incoming states span and each incoming momentum carries a single state,
the scattering symmetries commuting with translations all commute with each other. -/
lemma isLieAbelian_translationCentralizer (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i))
    (hin : Submodule.span ℂ (Set.range C.ket) = ⊤)
    (hr : ∀ a, Module.finrank ℂ (momentumSector P (k a)) = 1) :
    IsLieAbelian (translationCentralizer S P) := by
  refine ⟨fun Q R => Subtype.ext (LinearMap.ext_on hin ?_)⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := exists_apply_ket_eq_smul hk (hr a) Q
  obtain ⟨c', hc'⟩ := exists_apply_ket_eq_smul hk (hr a) R
  simp [Ring.lie_def, mul_apply_eq_comp, hc, hc', smul_smul, mul_comm]

end PairChannel
