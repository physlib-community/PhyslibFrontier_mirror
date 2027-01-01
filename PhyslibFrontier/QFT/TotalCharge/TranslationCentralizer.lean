/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.SymmetryAlgebra
public import PhyslibFrontier.QFT.PairChannel.IsDiagonal
/-!

# Translation centralizer in pair scattering

## i. Overview

We isolate the additive scattering symmetries commuting with all components of
one-particle energy-momentum. The components can be any indexed family of operators.
We impose their mutual commutativity and conservation only when showing that they
belong to the centralizer themselves. Linear changes of components need not be
permutations, so covariance uses the span of the generators.

For sharp external states the centralizer acts within joint momentum sectors.
Distinct labels may share a momentum, for instance when they distinguish spin states.
The block condition characterizes commutation when the external states are complete
in the algebraic sense. This does not assume a spectral decomposition on a Hilbert space.

## ii. Key results

- `PairChannel.translationCentralizer` : additive symmetries commuting with translations.
- `PairChannel.conj_mem_translationCentralizer_iff` : finite covariance.
- `PairChannel.mem_translationCentralizer_iff` : characterization by momentum blocks.

## iii. Table of contents

- A. Translation generators and their centralizer
- B. Covariance under scattering symmetries
- C. Momentum blocks

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {ι κ : Type*} (S : Module.End ℂ (H ⊗[ℂ] H)) (P : ι → Module.End ℂ H)

/-!

## A. Translation generators and their centralizer

-/

/-- The Lie subalgebra of additive symmetries of the scattering block `S` commuting
with each translation generator in the family `P`. -/
def translationCentralizer : LieSubalgebra ℂ (Module.End ℂ H) where
  carrier := {Q | Q ∈ symmetryAlgebra S ∧ ∀ i, Commute Q (P i)}
  zero_mem' := ⟨(symmetryAlgebra S).zero_mem, fun _ => Commute.zero_left _⟩
  add_mem' h k := ⟨(symmetryAlgebra S).add_mem h.1 k.1,
    fun i => (h.2 i).add_left (k.2 i)⟩
  smul_mem' a Q h := by
    refine ⟨(symmetryAlgebra S).smul_mem a h.1, fun i => ?_⟩
    rw [commute_iff_eq, smul_mul_assoc, mul_smul_comm, (h.2 i).eq]
  lie_mem' h k := by
    refine ⟨(symmetryAlgebra S).lie_mem h.1 k.1, fun i => ?_⟩
    rw [Ring.lie_def]
    exact ((h.2 i).mul_left (k.2 i)).sub_left ((k.2 i).mul_left (h.2 i))

variable {S P} {Q R : Module.End ℂ H}

lemma mem_translationCentralizer : Q ∈ translationCentralizer S P ↔
    Q ∈ symmetryAlgebra S ∧ ∀ i, Commute Q (P i) := Iff.rfl

lemma translationCentralizer_le_symmetryAlgebra :
    translationCentralizer S P ≤ symmetryAlgebra S := fun _ h => h.1

/-- The identity generator commutes with scattering and with translations. -/
lemma one_mem_translationCentralizer : (1 : Module.End ℂ H) ∈ translationCentralizer S P :=
  ⟨one_mem_symmetryAlgebra S, fun _ => Commute.one_left _⟩

/-- Mutually commuting conserved momentum components belong to the translation centralizer. -/
lemma mem_translationCentralizer_of_commute (hs : ∀ i, P i ∈ symmetryAlgebra S)
    (hp : ∀ i j, Commute (P i) (P j)) (i : ι) : P i ∈ translationCentralizer S P :=
  ⟨hs i, hp i⟩

/-- Every linear combination of translation generators commutes with every symmetry
in the translation centralizer. -/
lemma commute_of_mem_translationCentralizer (h : Q ∈ translationCentralizer S P)
    (hr : R ∈ Submodule.span ℂ (Set.range P)) : Commute Q R := by
  induction hr using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h.2 i
  | zero => exact Commute.zero_right _
  | add _ _ _ _ hx hy => exact hx.add_right hy
  | smul a x _ hx => rw [commute_iff_eq, mul_smul_comm, smul_mul_assoc, hx.eq]

/-- Imposing commutation with more independent translation generators can only
reduce the symmetry centralizer. -/
lemma translationCentralizer_le_of_span_le {T : κ → Module.End ℂ H}
    (h : Submodule.span ℂ (Set.range T) ≤ Submodule.span ℂ (Set.range P)) :
    translationCentralizer S P ≤ translationCentralizer S T := by
  intro Q hQ
  exact ⟨hQ.1, fun i => commute_of_mem_translationCentralizer hQ
    (h (Submodule.subset_span (Set.mem_range_self i)))⟩

/-- A change of basis of translation generators leaves the centralizer unchanged. -/
lemma translationCentralizer_eq_of_span_eq {T : κ → Module.End ℂ H}
    (h : Submodule.span ℂ (Set.range P) = Submodule.span ℂ (Set.range T)) :
    translationCentralizer S P = translationCentralizer S T :=
  le_antisymm (translationCentralizer_le_of_span_le h.ge)
    (translationCentralizer_le_of_span_le h.le)

/-!

## B. Covariance under scattering symmetries

-/

/-- An infinitesimal scattering symmetry that maps translations into translations
by commutation also maps their centralizer into itself by commutation. -/
lemma lie_mem_translationCentralizer (hR : R ∈ symmetryAlgebra S)
    (hr : ∀ i, ⁅R, P i⁆ ∈ Submodule.span ℂ (Set.range P))
    (hQ : Q ∈ translationCentralizer S P) : ⁅R, Q⁆ ∈ translationCentralizer S P := by
  refine ⟨(symmetryAlgebra S).lie_mem hR hQ.1, fun i => ?_⟩
  have h₁ : ⁅Q, P i⁆ = 0 := by rw [Ring.lie_def, (hQ.2 i).eq, sub_self]
  have h₂ : ⁅Q, ⁅R, P i⁆⁆ = 0 := by
    rw [Ring.lie_def Q, (commute_of_mem_translationCentralizer hQ (hr i)).eq, sub_self]
  have he := leibniz_lie R Q (P i)
  rw [h₁, lie_zero, h₂, add_zero, Ring.lie_def] at he
  exact sub_eq_zero.mp he.symm

variable {U : H ≃ₗ[ℂ] H} {T : κ → Module.End ℂ H}

/-- A finite scattering symmetry takes a charge commuting with the original momentum
components to one commuting with every momentum component whose pullback is a linear
combination of those original components. -/
lemma conj_mem_translationCentralizer (hU : U ∈ symmetryGroup S)
    (ht : ∀ i, U.symm.conj (T i) ∈ Submodule.span ℂ (Set.range P))
    (hQ : Q ∈ translationCentralizer S P) : U.conj Q ∈ translationCentralizer S T := by
  refine ⟨conj_mem_symmetryAlgebra S Q U hU hQ.1, fun i => ?_⟩
  rw [commute_iff_eq]
  ext w
  have he := LinearMap.congr_fun (commute_of_mem_translationCentralizer hQ (ht i)).eq
    (U.symm w)
  simpa only [mul_apply_eq_comp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply] using congrArg U he

/-- A finite scattering symmetry preserving the translation span in both directions
preserves the translation centralizer in both directions. -/
lemma conj_mem_translationCentralizer_iff (hU : U ∈ symmetryGroup S)
    (hp : ∀ i, U.conj (P i) ∈ Submodule.span ℂ (Set.range P))
    (hi : ∀ i, U.symm.conj (P i) ∈ Submodule.span ℂ (Set.range P)) :
    U.conj Q ∈ translationCentralizer S P ↔ Q ∈ translationCentralizer S P := by
  refine ⟨fun h => ?_, conj_mem_translationCentralizer hU hi⟩
  have hu : U.symm ∈ symmetryGroup S := (symmetryGroup S).inv_mem hU
  have he : U.symm.conj (U.conj Q) = Q := by
    ext w
    simp
  exact he ▸ conj_mem_translationCentralizer hu hp h

/-!

## C. Momentum blocks

-/

variable {V : Type*} {C : PairChannel V H} {p : ι → V → ℝ}

/-- A charge commuting with translations sends each sharp incoming state to a state
with the same momentum eigenvalues or to zero. -/
lemma onKet_of_mem_translationCentralizer (hp : ∀ i, C.IsDiagonal (P i) (p i))
    (hQ : Q ∈ translationCentralizer S P) (i : ι) (a : V) :
    P i (Q (C.ket a)) = (p i a : ℂ) • Q (C.ket a) := by
  simpa only [mul_apply_eq_comp, (hp i).onKet, map_smul] using
    LinearMap.congr_fun (hQ.2 i).eq.symm (C.ket a)

/-- A charge in the translation centralizer cannot connect states of different momenta. -/
lemma bra_apply_eq_zero_of_mem_translationCentralizer (hp : ∀ i, C.IsDiagonal (P i) (p i))
    (hQ : Q ∈ translationCentralizer S P) {a b : V} (hne : ∃ i, p i a ≠ p i b) :
    C.bra b (Q (C.ket a)) = 0 := by
  obtain ⟨i, hi⟩ := hne
  have he := congrArg (C.bra b) (onKet_of_mem_translationCentralizer hp hQ i a)
  rw [(hp i).onBra, map_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp (by rw [sub_mul, he, sub_self] :
    ((p i b : ℂ) - (p i a : ℂ)) * C.bra b (Q (C.ket a)) = 0)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hi.symm))

/-- For spanning kets and separating bras, an additive scattering symmetry belongs
to the translation centralizer exactly when it has no matrix elements between
distinct momentum sectors. -/
lemma mem_translationCentralizer_iff (hp : ∀ i, C.IsDiagonal (P i) (p i))
    (hin : Submodule.span ℂ (Set.range C.ket) = ⊤)
    (hout : ∀ w, (∀ b, C.bra b w = 0) → w = 0) (hs : Q ∈ symmetryAlgebra S) :
    Q ∈ translationCentralizer S P ↔
      ∀ a b, (∃ i, p i a ≠ p i b) → C.bra b (Q (C.ket a)) = 0 := by
  refine ⟨fun h _ _ => bra_apply_eq_zero_of_mem_translationCentralizer hp h,
    fun h => ⟨hs, fun i => ?_⟩⟩
  rw [commute_iff_eq, ← sub_eq_zero]
  apply LinearMap.ext_on hin
  rintro _ ⟨a, rfl⟩
  rw [LinearMap.zero_apply]
  apply hout
  intro b
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, (hp i).onKet,
    map_smul, map_sub, map_smul, smul_eq_mul, (hp i).onBra]
  by_cases he : p i a = p i b
  · rw [he, sub_self]
  rw [h a b ⟨i, he⟩, mul_zero, mul_zero, sub_self]

end PairChannel
