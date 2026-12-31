/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.IsQuasiFree
public import Mathlib.Tactic.Module

/-!
# Majorana fields from fermion annihilation operators

## i. Overview

A complex amplitude for each mode specifies a real linear combination of both Majoranas
of every mode. We use the amplitude for creation and its conjugate for annihilation.
The real part of the one-particle inner product fixes the anticommutator.

An occupation vector is killed by annihilation on empty modes and by creation on filled
modes. Its field correlations obey Wick's rule. Filling a mode conjugates its contribution
to the vacuum two-point function.

## ii. Key results

- `ofAnnihilation` constructs the fields for finitely many modes.
- `isQuasiFree_ofAnnihilation` gives Wick's rule and the two-point function.

## iii. Table of contents

- A. Majorana fields
- B. Occupation vectors

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and
  Anticommutation Relations, sections 7.1 and 10.1,
  https://arxiv.org/pdf/math-ph/0511030#page=29 and
  https://arxiv.org/pdf/math-ph/0511030#page=46. [ref: derezinski2006]
-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (a : ι → H →L[ℂ] H)
  (ha : ∀ i j, a i * a j + a j * a i = 0)
  (hm : ∀ i j, a i * star (a j) + star (a j) * a i = if i = j then 1 else 0)

/-! ## A. Majorana fields -/

omit [Fintype ι] in
include ha hm in
private lemma mode_anticommutation (i j : ι) (z w : ℂ) :
    (z • star (a i) + conj z • a i) * (w • star (a j) + conj w • a j) +
    (w • star (a j) + conj w • a j) * (z • star (a i) + conj z • a i) =
      if i = j then (2 * ((w * conj z).re : ℂ)) • 1 else 0 := by
  have hc : star (a i) * star (a j) + star (a j) * star (a i) = 0 := by
    simpa only [star_add, star_mul, star_zero] using congrArg star (ha j i)
  calc
    _ = (z * w) • (star (a i) * star (a j) + star (a j) * star (a i)) +
        (conj z * conj w) • (a i * a j + a j * a i) +
        (z * conj w) • (a j * star (a i) + star (a i) * a j) +
        (w * conj z) • (a i * star (a j) + star (a j) * a i) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    _ = _ := by
      rw [hc, ha, hm, hm]
      by_cases h : i = j
      · simp only [h, ↓reduceIte, smul_zero, zero_add, ← add_smul]
        congr 1
        apply Complex.ext <;> simp <;> ring
      · simp [h, Ne.symm h]

/-- The CAR system of a finite family of fermionic annihilation operators, with complex
one-particle amplitudes regarded as a real space of field labels. -/
def ofAnnihilation (ha : ∀ i j, a i * a j + a j * a i = 0)
    (hm : ∀ i j, a i * star (a j) + star (a j) * a i = if i = j then 1 else 0) :
    CARSystem (innerₗ (EuclideanSpace ℂ ι)) (H →L[ℂ] H) where
  toLinearMap := {
    toFun x := ∑ i, (x i • star (a i) + conj (x i) • a i)
    map_add' x y := by
      simp only [PiLp.add_apply, map_add, add_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by abel
    map_smul' r x := by
      simp [Finset.smul_sum, smul_add, mul_smul,
        ← Complex.coe_smul] }
  star_apply' x := by simp [star_sum, star_smul, add_comm]
  anticommutation_relation' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib, mode_anticommutation a ha hm]
    simp [innerₗ_apply_apply, real_inner_eq_re_inner ℂ, PiLp.inner_apply,
      Finset.mul_sum, Finset.sum_smul]

lemma ofAnnihilation_apply (x : EuclideanSpace ℂ ι) :
    ofAnnihilation a ha hm x = ∑ i, (x i • star (a i) + conj (x i) • a i) := rfl

/-- A single complex amplitude selects a linear combination of the two Majoranas of a mode. -/
lemma ofAnnihilation_single (i : ι) (z : ℂ) :
    ofAnnihilation a ha hm (EuclideanSpace.single i z) = z • star (a i) + conj z • a i := by
  rw [ofAnnihilation_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-! ## B. Occupation vectors -/

variable {Ψ : H} (S : Finset ι)
  (he : ∀ i ∉ S, a i Ψ = 0) (hf : ∀ i ∈ S, star (a i) Ψ = 0)

include he hf in
/-- On an occupation vector a quarter turn of the field amplitude gives the imaginary
unit times the field action if the turn is reversed on filled modes. -/
lemma ofAnnihilation_apply_occupation_phase (x : EuclideanSpace ℂ ι) :
    ofAnnihilation a ha hm
      (WithLp.toLp 2 fun i => if i ∈ S then -I * x i else I * x i) Ψ =
      I • ofAnnihilation a ha hm x Ψ := by
  have ev (f : ι → H →L[ℂ] H) : (∑ i, f i) Ψ = ∑ i, f i Ψ :=
    map_sum (ContinuousLinearMap.apply ℂ H Ψ) f Finset.univ
  simp only [ofAnnihilation_apply, ev, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi, hf i hi, mul_smul]
  · simp [hi, he i hi, mul_smul]

include he hf in
/-- Every normalized occupation vector is quasi-free with the vacuum contraction
conjugated on filled modes. -/
lemma isQuasiFree_ofAnnihilation (h : ‖Ψ‖ = 1) :
    (ofAnnihilation a ha hm).IsQuasiFree Ψ ∧ ∀ x y,
      (ofAnnihilation a ha hm).twoPointFunction Ψ x y =
        ∑ i, if i ∈ S then x i * conj (y i) else y i * conj (x i) := by
  obtain ⟨hw, ht⟩ := (ofAnnihilation a ha hm).isQuasiFree_of_apply_eq_I_smul h _
    (ofAnnihilation_apply_occupation_phase a ha hm S he hf)
  refine ⟨hw, fun x y => ?_⟩
  rw [ht]
  simp only [innerₗ_apply_apply, real_inner_eq_re_inner ℂ, PiLp.inner_apply,
    RCLike.re_to_complex, Complex.ofReal_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> apply Complex.ext <;> simp [hi] <;> ring

/-- The vacuum of a finite family of fermions is quasi-free with the one-particle
inner product as its two-point function. -/
lemma isQuasiFree_ofAnnihilation_vacuum (h : ‖Ψ‖ = 1) (hv : ∀ i, a i Ψ = 0) :
    (ofAnnihilation a ha hm).IsQuasiFree Ψ ∧ ∀ x y,
      (ofAnnihilation a ha hm).twoPointFunction Ψ x y = ⟪x, y⟫_ℂ := by
  simpa [PiLp.inner_apply] using isQuasiFree_ofAnnihilation a ha hm ∅
    (fun i _ => hv i) (by simp) h

/-- Joint eigenvectors of the fermion number projections with definite occupations
satisfy Wick's rule with the corresponding particle and hole contractions. -/
lemma isQuasiFree_ofAnnihilation_of_occupation (h : ‖Ψ‖ = 1)
    (hn : ∀ i, (star (a i) * a i) Ψ = if i ∈ S then Ψ else 0) :
    (ofAnnihilation a ha hm).IsQuasiFree Ψ ∧ ∀ x y,
      (ofAnnihilation a ha hm).twoPointFunction Ψ x y =
        ∑ i, if i ∈ S then x i * conj (y i) else y i * conj (x i) := by
  refine isQuasiFree_ofAnnihilation a ha hm S ?_ ?_ h
  · intro i hi
    have he := hn i
    rw [ite_eq_right hi] at he
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    simpa using congrArg (fun v => ⟪Ψ, v⟫_ℂ) he
  · intro i hi
    have he := congrArg (fun T : H →L[ℂ] H => T Ψ) (hm i i)
    have ho := hn i
    simp [hi] at ho
    simp [ho] at he
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_star]
    simpa using congrArg (fun v => ⟪Ψ, v⟫_ℂ) he

end QuantumMechanics.CARSystem
