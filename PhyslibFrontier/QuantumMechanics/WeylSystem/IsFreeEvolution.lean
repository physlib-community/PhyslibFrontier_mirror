/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.ArakiWoods
/-!

# Unitary free evolution in the Araki–Woods representation

## i. Overview

A free oscillator rotates the phase-space labels of its Weyl operators. In a stationary
quasi-free state we can ask for unitaries that carry out these rotations and fix the state
vector. Fixing the vector removes the phase ambiguity when the vector is cyclic.

In the Araki–Woods representation the relevant cyclic vector is the vacuum for the *doubled*
Weyl system. The mirror modes rotate backwards. The resulting unitary group implements the
same evolution of labels in both the left and right representations, even for empty modes.
No cyclicity for the left or right representation separately is needed.

## ii. Key results

- `WeylSystem.IsFreeEvolution` : a strongly continuous unitary group implementing the rotations.
- `WeylSystem.IsQuasiFree.existsUnique_isFreeEvolution` : implementation for a cyclic
  quasi-free state with invariant covariance.
- `WeylSystem.exists_isFreeEvolution_leftArakiWoods_rightArakiWoods_schrodingerRepresentation` :
  one group for all occupation numbers on the doubled Schrödinger space.

## iii. Table of contents

- A. Unitary implementation
- B. Stationary quasi-free states
- C. The doubled system

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4 (11) (free dynamics in the Araki–Woods representation),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.WeylSystem

open scoped NNReal

variable {n : ℕ}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : H} {ε : Fin n → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-!

## A. Unitary implementation

-/

section

variable {ω : LinearMap.BilinForm ℝ (Space n × Space n)}
  {W : WeylSystem ω (H →L[ℂ] H)}

/-- A strongly continuous unitary group implementing the free Heisenberg evolution of the
Weyl operators with mode frequencies `ε` and fixing the reference vector `Ω`. -/
structure IsFreeEvolution (W : WeylSystem ω (H →L[ℂ] H)) (ε : Fin n → ℝ) (Ω : H)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop where
  /-- The state vector is stationary. -/
  fixed (t : ℝ) : U t Ω = Ω
  /-- Time evolution rotates the Weyl labels. -/
  intertwine (t : ℝ) (x : Space n × Space n) (ψ : H) :
    U t (W x ψ) = W (Space.freeEvolution ε t x) (U t ψ)
  /-- The evolution starts at the identity. -/
  zero_apply (ψ : H) : U 0 ψ = ψ
  /-- Successive time intervals add. -/
  add_apply (s t : ℝ) (ψ : H) : U (s + t) ψ = U s (U t ψ)
  /-- Every state evolves continuously. -/
  continuous_apply (ψ : H) : Continuous fun t => U t ψ

/-- Fixing a cyclic vector determines the free evolution unitaries uniquely. -/
lemma IsFreeEvolution.unique {U' : ℝ → H ≃ₗᵢ[ℂ] H} (h : W.IsFreeEvolution ε Ω U)
    (h' : W.IsFreeEvolution ε Ω U')
    (hd : DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω)) : U = U' := by
  funext t
  apply linearIsometryEquiv_ext_of_denseRange_linearCombination hd
  intro x
  rw [h.intertwine, h'.intertwine, h.fixed, h'.fixed]

/-- In a regular Weyl system, unitaries implementing free rotations and fixing a cyclic vector
form a strongly continuous group. -/
lemma isFreeEvolution_of_intertwine (hω : ω.IsAlt) (hW : W.IsRegular)
    (hd : DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω))
    (hf : ∀ t, U t Ω = Ω)
    (hi : ∀ t x ψ, U t (W x ψ) = W (Space.freeEvolution ε t x) (U t ψ)) :
    W.IsFreeEvolution ε Ω U := by
  refine ⟨hf, hi, ?_, ?_, ?_⟩
  · have h : U 0 = LinearIsometryEquiv.refl ℂ H := by
      apply linearIsometryEquiv_ext_of_denseRange_linearCombination hd
      intro x
      rw [hi, hf, Space.freeEvolution_zero]
      rfl
    simp [h]
  · intro s t ψ
    have h : U (s + t) = (U t).trans (U s) := by
      apply linearIsometryEquiv_ext_of_denseRange_linearCombination hd
      intro x
      simp only [LinearIsometryEquiv.trans_apply, hi, hf, Space.freeEvolution_add]
    rw [h]
    rfl
  · intro ψ
    refine hd.induction_on (p := fun φ => Continuous fun t => U t φ) ψ ?_ ?_
    · refine isClosed_of_closure_subset fun φ hφ =>
        continuous_of_uniform_approx_of_continuous fun u hu => ?_
      obtain ⟨r, hr, hru⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨χ, hχ, hdist⟩ := Metric.mem_closure_iff.1 hφ r hr
      refine ⟨fun t => U t χ, hχ, fun t => hru ?_⟩
      rwa [(U t).isometry.dist_eq]
    · intro c
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hi, hf]
      refine continuous_finsetSum _ fun x _ => Continuous.const_smul ?_ (c x)
      exact (hW.continuous_apply hω Ω).comp (Space.continuous_freeEvolution ε x)

end

/-!

## B. Stationary quasi-free states

-/

section

variable {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)}

/-- A cyclic quasi-free state with invariant covariance admits a unique unitary free evolution
fixing its state vector. -/
lemma IsQuasiFree.existsUnique_isFreeEvolution {η : LinearMap.BilinForm ℝ (Space n × Space n)}
    (h : W.IsQuasiFree η Ω) (hd : DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω))
    (hη : ∀ t x, η (Space.freeEvolution ε t x) (Space.freeEvolution ε t x) = η x x) :
    ∃! U, W.IsFreeEvolution ε Ω U := by
  choose U hf hi using fun t => h.exists_linearIsometryEquiv_apply_comp
    (Space.freeEvolution ε t) (Space.symplecticForm_freeEvolution ε t) hd h hd (hη t)
  have hω := Space.symplecticForm_isAlt n
  have hU := isFreeEvolution_of_intertwine hω (h.isRegular hω hd) hd hf hi
  exact ⟨U, hU, fun _ h' => h'.unique hU hd⟩

/-- A cyclic quasi-free state specified by mean mode occupations admits free evolution for any
choice of frequencies. -/
lemma IsQuasiFree.existsUnique_isFreeEvolution_occupationCovariance {ρ : Fin n → ℝ≥0}
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    (hd : DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω)) (ε : Fin n → ℝ) :
    ∃! U, W.IsFreeEvolution ε Ω U :=
  h.existsUnique_isFreeEvolution hd fun t x => Space.occupationCovariance_freeEvolution ρ ε t x x

end

/-!

## C. The doubled system

-/

variable {W : WeylSystem (Space.symplecticForm (n + n)) (H →L[ℂ] H)}

/-- Opposite rotations of the two sets of modes implement the free dynamics in the left
Araki–Woods representation. -/
lemma IsFreeEvolution.leftArakiWoods (h : W.IsFreeEvolution (Fin.append ε (-ε)) Ω U)
    (ρ : Fin n → ℝ≥0) : (W.leftArakiWoods ρ).IsFreeEvolution ε Ω U := by
  refine ⟨h.fixed, ?_, h.zero_apply, h.add_apply, h.continuous_apply⟩
  intro t x ψ
  rw [leftArakiWoods_apply, h.intertwine, Space.freeEvolution_arakiWoodsMap,
    leftArakiWoods_apply]

/-- Opposite rotations of the two sets of modes implement the free dynamics in the right
Araki–Woods representation. -/
lemma IsFreeEvolution.rightArakiWoods (h : W.IsFreeEvolution (Fin.append ε (-ε)) Ω U)
    (ρ : Fin n → ℝ≥0) : (W.rightArakiWoods ρ).IsFreeEvolution ε Ω U := by
  refine ⟨h.fixed, ?_, h.zero_apply, h.add_apply, h.continuous_apply⟩
  intro t x ψ
  rw [rightArakiWoods_apply, h.intertwine, Space.freeEvolution_arakiWoodsMap,
    rightArakiWoods_apply]

/-- In the doubled Schrödinger representation a single vacuum and unitary group realise the
stationary free dynamics of both Araki–Woods representations for all occupation numbers. -/
lemma exists_isFreeEvolution_leftArakiWoods_rightArakiWoods_schrodingerRepresentation
    (ε : Fin n → ℝ) :
    ∃ Ω U, (schrodingerRepresentation (n + n)).IsQuasiFree (Space.vacuumCovariance (n + n)) Ω ∧
      (schrodingerRepresentation (n + n)).IsFreeEvolution (Fin.append ε (-ε)) Ω U ∧
      ∀ ρ : Fin n → ℝ≥0,
        ((schrodingerRepresentation (n + n)).leftArakiWoods ρ).IsFreeEvolution ε Ω U ∧
        ((schrodingerRepresentation (n + n)).rightArakiWoods ρ).IsFreeEvolution ε Ω U := by
  have hirr := schrodingerRepresentation_isIrreducible (n + n)
  have := hirr.nontrivial
  obtain ⟨Ω, h⟩ := exists_isQuasiFree_vacuumCovariance
    (schrodingerRepresentation_isRegular (n + n))
  obtain ⟨U, hU, _⟩ := h.existsUnique_isFreeEvolution (hirr.denseRange_linearCombination h.ne_zero)
    fun t x => Space.vacuumCovariance_freeEvolution (Fin.append ε (-ε)) t x x
  exact ⟨Ω, U, h, hU, fun ρ => ⟨hU.leftArakiWoods ρ, hU.rightArakiWoods ρ⟩⟩

end QuantumMechanics.WeylSystem
