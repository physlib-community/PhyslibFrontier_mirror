/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.IsFull
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.WickContraction.ExtractEquiv
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Generator
/-!

# Wick's rule in a quasi-free state

## i. Overview

Wick's rule says that in a Gaussian state the two-point function determines all higher
correlations. In this module we prove it for a quasi-free state `Ψ` with covariance `η`. Here `Ψ` is
a state of a Weyl system `W` for the symplectic form `ω` on phase space. The two-point function of
the field operators `Φ(x)` and `Φ(y)` of two phase-space vectors `x` and `y` is
`G(x, y) = (η(x, y) + η(y, x))/4 + iω(x, y)/2`, by
`WeylSystem.IsQuasiFree.inner_generator_generator`.

For the Weyl operators `W(xᵢ)` of phase-space vectors `x₁, …, xₙ`, the correlation
`⟨Ψ, W(x₁) ⋯ W(xₙ) Ψ⟩` is the product of the one-point functions `⟨Ψ, W(xᵢ) Ψ⟩` times one
factor `e^{-G(xᵢ, xⱼ)}` for each pair `i < j`.

For the field operators, every product `Φ(x₁) ⋯ Φ(xₙ)` is defined on `Ψ`, by
`WeylSystem.IsQuasiFree.mem_domain_prod_generator`. Its expectation value is the sum over all
pairings of the `n` fields. Each pairing contributes the product of the two-point
functions of its pairs. A pairing is a full `WickContraction n`, which leaves no field uncontracted.
For example, the moment `⟨Ψ, Φ(x₁) Φ(x₂) Φ(x₃) Φ(x₄) Ψ⟩` is
`G(x₁, x₂) G(x₃, x₄) + G(x₁, x₃) G(x₂, x₄) + G(x₁, x₄) G(x₂, x₃)`.

## ii. Key results

- `WeylSystem.IsQuasiFree.wick_rule_weyl` : Wick's rule for products of Weyl operators.
- `WeylSystem.IsQuasiFree.inner_apply_apply_of_mem_graph_prod_generator` : the induction behind
  Wick's rule, for field operators shifted by numbers.
- `WeylSystem.IsQuasiFree.inner_apply_prod_generator` : the correlation of a Weyl operator with a
  product of field operators, as a sum over Wick contractions.
- `WeylSystem.IsQuasiFree.wick_rule` : Wick's rule for the moments of the fields.
- `WeylSystem.IsQuasiFree.inner_prod_generator_eq_zero_of_odd` : odd moments vanish.
- `WeylSystem.IsQuasiFree.wick_rule_apply` : Wick's rule in a displaced quasi-free state.

## iii. Table of contents

- A. Wick's rule for Weyl operators
- B. Wick's rule for field operators
- C. Wick's rule in a displaced quasi-free state

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1, Theorem 9.2 (the moments of the fields as sums over pairings),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem2. [ref: derezinski2006]
* G. C. Wick, The Evaluation of the Collision Matrix, Phys. Rev. 80 (1950), 268–272. Wick's rule
  is named after this paper. Its abstract on p. 268 announces an algebraic theorem that simplifies
  Dyson's reduction of the S-matrix to a sum over Feynman graphs.
  https://journals.aps.org/pr/abstract/10.1103/PhysRev.80.268. [ref: wick_1950]
* Wikipedia contributors, Wick's theorem, section Statement of the theorem (Wick's theorem, which
  writes a product of creation and annihilation operators as a sum of normal-ordered products
  with contractions). <https://en.wikipedia.org/wiki/Wick%27s_theorem#Statement_of_the_theorem>.
  [ref: wikipedia_wicks_theorem]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem ω (H →L[ℂ] H)} {η : LinearMap.BilinForm ℝ V} {Ψ : H}

/-!

## A. Wick's rule for Weyl operators

-/

/-- **Wick's rule** for the Weyl operators in a quasi-free state `Ψ`. For phase-space vectors
`x₁, …, xₙ`, the correlation `⟨Ψ, W(x₁) ⋯ W(xₙ) Ψ⟩` is the product of the expectation values
`⟨Ψ, W(xᵢ) Ψ⟩` times one factor `e^{-G(xᵢ, xⱼ)}` for each pair `i < j`. Here
`G(x, y) = (η(x, y) + η(y, x))/4 + iω(x, y)/2` is the two-point function of the fields, with the
covariance `η` of the state and the symplectic form `ω`. -/
lemma IsQuasiFree.wick_rule_weyl (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V) :
    ⟪Ψ, (List.ofFn fun i => W (x i)).prod Ψ⟫_ℂ =
      (∏ i, ⟪Ψ, W (x i) Ψ⟫_ℂ) * ∏ i, ∏ j ∈ Finset.Ioi i,
        cexp (-((η (x i) (x j) + η (x j) (x i) : ℂ) / 4 + I * ω (x i) (x j) / 2)) := by
  have hx (i : Fin n) : ⟪Ψ, W (x i) Ψ⟫_ℂ = cexp (-(η (x i) (x i) : ℂ) / 4) := h (x i)
  rw [prod_ofFn_apply, smul_apply, inner_smul_right, h, LinearMap.BilinForm.apply_sum_sum]
  simp only [hx, ← exp_sum, ← exp_add]
  congr 1
  push_cast
  simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

/-!

## B. Wick's rule for field operators

-/

/-- The induction behind Wick's rule. Let `Ψ` be a quasi-free state and `D` a bounded operator that
shifts each field operator `Φ(xᵢ)` by a number `aᵢ`, as `D Φ(xᵢ) = (Φ(xᵢ) + aᵢ) D`. Let
`χ = Φ(x₁) ⋯ Φ(xₙ) ψ` for a state `ψ` with `D ψ = Ψ`. Here `x₁, …, xₙ` and `z` are phase-space
vectors. Then `⟨Ψ, W(z) D χ⟩` is `⟨Ψ, W(z) Ψ⟩` times
a sum over all Wick contractions of the `n` fields. Each contracted pair `j < k` contributes its
two-point function `⟨Φ(xⱼ) Ψ, Φ(xₖ) Ψ⟩`. Each uncontracted field `Φ(xₖ)` contributes
`i ⟨Φ(z) Ψ, Φ(xₖ) Ψ⟩ + aₖ`. -/
lemma IsQuasiFree.inner_apply_apply_of_mem_graph_prod_generator (h : W.IsQuasiFree η Ψ) {n : ℕ}
    (x : Fin n → V) (D : H →L[ℂ] H) (a : Fin n → ℂ)
    (hD : ∀ i ψ φ, (ψ, φ) ∈ (W.generator (x i)).graph →
      (D ψ, D φ - a i • D ψ) ∈ (W.generator (x i)).graph)
    {ψ χ : H} (hψ : D ψ = Ψ) (hχ : (ψ, χ) ∈ (List.ofFn fun i => W.generator (x i)).prod.graph)
    (z : V) :
    ⟪Ψ, W z (D χ)⟫_ℂ = ⟪Ψ, W z Ψ⟫_ℂ * ∑ c : WickContraction n,
      (∏ p, ⟪W.generator (x (c.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
        W.generator (x (c.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ) *
      ∏ i ∈ c.uncontracted, (I * ⟪W.generator z ⟨Ψ, h.mem_domain_generator z⟩,
        W.generator (x i) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ + a i) := by
  set G : V → V → ℂ := fun x y => ⟪W.generator x ⟨Ψ, h.mem_domain_generator x⟩,
    W.generator y ⟨Ψ, h.mem_domain_generator y⟩⟫_ℂ
  induction n generalizing z χ with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil] at hχ
    obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hχ
    have : IsEmpty (WickContraction.empty (n := 0)).1 := Finset.isEmpty_coe_sort.2
      (Finset.card_eq_zero.1 ((WickContraction.card_zero_iff_empty _).2 rfl))
    rw [WickContraction.sum_WickContraction_nil, Finset.univ_eq_empty, Finset.prod_empty]
    simp [hψ]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, LinearPMap.mem_graph_mul_iff] at hχ
    obtain ⟨φ, hφ, hφχ⟩ := hχ
    have hfield (w : V) (b : ℂ) :
        HasDerivAt (fun t : ℝ => I * G (z + t • x 0) w + b) (I * G (x 0) w) 0 := by
      simpa [G, h.inner_generator_add_smul_generator] using
        ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (G (x 0) w)).const_add
          (G z w)).const_mul I).add_const b
    have hih (w : V) := ih (fun i => x i.succ) (fun i => a i.succ) (fun i => hD i.succ) hφ w
    have hstep := h.inner_apply_of_mem_graph_generator (hD 0 _ _ hφχ) hih
      (HasDerivAt.fun_sum fun c _ => (HasDerivAt.fun_finsetProd (u := c.uncontracted)
        fun i _ => hfield (x i.succ) (a i.succ)).const_mul _)
    have hsplit : ⟪Ψ, W z (D χ)⟫_ℂ =
        ⟪Ψ, W z (D χ - a 0 • D φ)⟫_ℂ + a 0 * ⟪Ψ, W z (D φ)⟫_ℂ := by
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, sub_add_cancel]
    rw [WickContraction.sum_prod_mul_prod_uncontracted_succ (fun i j => G (x i) (x j))
      (fun i => I * G z (x i) + a i), hsplit, hstep, hih]
    simp only [zero_smul, add_zero, smul_eq_mul]
    rw [mul_left_comm (a 0), ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsum : ∑ j ∈ c.uncontracted,
        (∏ i ∈ c.uncontracted.erase j, (I * G z (x i.succ) + a i.succ)) * (I * G (x 0) (x j.succ)) =
        I * ∑ j ∈ c.uncontracted,
          G (x 0) (x j.succ) * ∏ i ∈ c.uncontracted.erase j, (I * G z (x i.succ) + a i.succ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    linear_combination (-(∏ p, G (x (c.fstFieldOfContract p).succ)
      (x (c.sndFieldOfContract p).succ)) * ∑ j ∈ c.uncontracted, G (x 0) (x j.succ) *
        ∏ i ∈ c.uncontracted.erase j, (I * G z (x i.succ) + a i.succ)) * I_sq

/-- The correlation of a Weyl operator `W(y)` with a product `Φ(x₁) ⋯ Φ(xₙ)` of field operators in a
quasi-free state `Ψ`, for phase-space vectors `y` and `x₁, …, xₙ`. It is `⟨Ψ, W(y) Ψ⟩` times
a sum over all Wick contractions of the `n` fields. Each contracted pair `j < k` contributes its
two-point function `⟨Φ(xⱼ) Ψ, Φ(xₖ) Ψ⟩`. Each uncontracted field `Φ(xₖ)` contributes the two-point
function `⟨Φ(y) Ψ, Φ(xₖ) Ψ⟩` times the imaginary unit. -/
lemma IsQuasiFree.inner_apply_prod_generator (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V)
    (y : V) :
    ⟪Ψ, W y ((List.ofFn fun i => W.generator (x i)).prod ⟨Ψ, h.mem_domain_prod_generator x⟩)⟫_ℂ =
      ⟪Ψ, W y Ψ⟫_ℂ * ∑ c : WickContraction n,
        (∏ p, ⟪W.generator (x (c.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
          W.generator (x (c.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ) *
        ∏ i ∈ c.uncontracted, I * ⟪W.generator y ⟨Ψ, h.mem_domain_generator y⟩,
          W.generator (x i) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ := by
  simpa using h.inner_apply_apply_of_mem_graph_prod_generator x 1 (fun _ => 0)
    (fun _ _ _ hg => by simpa using hg) (ψ := Ψ) rfl
    (LinearPMap.mem_graph _ ⟨Ψ, h.mem_domain_prod_generator x⟩) y

/-- **Wick's rule** for the field operators `Φ(x)` in a quasi-free state `Ψ`. For phase-space
vectors `x₁, …, xₙ`, the moment `⟨Ψ, Φ(x₁) ⋯ Φ(xₙ) Ψ⟩` is a sum over the pairings of the `n` fields.
Each pairing contributes the product of the two-point functions of its pairs. -/
lemma IsQuasiFree.wick_rule (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V) :
    ⟪Ψ, (List.ofFn fun i => W.generator (x i)).prod ⟨Ψ, h.mem_domain_prod_generator x⟩⟫_ℂ =
      ∑ c : {c : WickContraction n // c.IsFull},
        ∏ p, ⟪W.generator (x (c.1.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
          W.generator (x (c.1.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ := by
  have hzero := h.inner_apply_prod_generator x 0
  simp only [apply_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K, h.norm_eq_one] at hzero
  rw [hzero, RCLike.ofReal_one, one_pow, one_mul, ← Finset.sum_subtype
    (Finset.univ.filter WickContraction.IsFull) (by simp) fun c : WickContraction n =>
      ∏ p, ⟪W.generator (x (c.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
        W.generator (x (c.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [show c.uncontracted = ∅ from hc, Finset.prod_empty, mul_one]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hc
    rw [Finset.prod_eq_zero hi (by simp [h.inner_generator_generator]), mul_zero]

/-- The moments of an odd number of fields vanish in a quasi-free state. -/
lemma IsQuasiFree.inner_prod_generator_eq_zero_of_odd (h : W.IsQuasiFree η Ψ) {n : ℕ} (hn : Odd n)
    (x : Fin n → V) :
    ⟪Ψ, (List.ofFn fun i => W.generator (x i)).prod ⟨Ψ, h.mem_domain_prod_generator x⟩⟫_ℂ = 0 := by
  have := Fintype.card_eq_zero_iff.1 (WickContraction.card_of_isfull_odd hn)
  rw [h.wick_rule, Finset.univ_eq_empty, Finset.sum_empty]

/-!

## C. Wick's rule in a displaced quasi-free state

A Weyl operator `W(y)` displaces a quasi-free state `Ψ`. This shifts the field operator `Φ(x)` by
the number `ω(y, x)`, where `ω` is the symplectic form. So in the state `W(y) Ψ` the fields
fluctuate as in `Ψ`, about the values `ω(y, x)`.

-/

/-- **Wick's rule** in a displaced quasi-free state `W(y) Ψ`, for a phase-space vector `y`. The
correlation of the fields `Φ(x₁) ⋯ Φ(xₙ)` of phase-space vectors `x₁, …, xₙ` is a sum over all Wick
contractions of the `n` fields. Each contracted pair `j < k` contributes its two-point function
`⟨Φ(xⱼ) Ψ, Φ(xₖ) Ψ⟩` in the state `Ψ`. Each uncontracted field `Φ(xₖ)` contributes the number
`ω(y, xₖ)`, with the symplectic form `ω`. -/
lemma IsQuasiFree.wick_rule_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (y : V) {n : ℕ}
    (x : Fin n → V) :
    ⟪W y Ψ, (List.ofFn fun i => W.generator (x i)).prod
        ⟨W y Ψ, h.mem_domain_prod_generator_apply hω y x⟩⟫_ℂ =
      ∑ c : WickContraction n,
        (∏ p, ⟪W.generator (x (c.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
          W.generator (x (c.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ) *
        ∏ i ∈ c.uncontracted, (ω y (x i) : ℂ) := by
  have hzero (w : V) : ⟪W.generator 0 ⟨Ψ, h.mem_domain_generator 0⟩,
      W.generator w ⟨Ψ, h.mem_domain_generator w⟩⟫_ℂ = 0 := by
    simp [h.inner_generator_generator]
  have hD (i : Fin n) (ψ φ : H) (hg : (ψ, φ) ∈ (W.generator (x i)).graph) :
      (W (-y) ψ, W (-y) φ - (ω y (x i) : ℂ) • W (-y) ψ) ∈ (W.generator (x i)).graph := by
    simpa [LinearMap.IsAlt.neg hω] using W.apply_mem_graph_generator (x i) hω (-y) hg
  have hsum := h.inner_apply_apply_of_mem_graph_prod_generator x (W (-y))
    (fun i => (ω y (x i) : ℂ)) hD (W.apply_neg_apply hω y Ψ)
    (LinearPMap.mem_graph _ ⟨W y Ψ, h.mem_domain_prod_generator_apply hω y x⟩) 0
  simpa only [apply_zero, one_apply_eq_self, ← inner_apply_eq_inner_apply_neg, hzero, mul_zero,
    zero_add, inner_self_eq_norm_sq_to_K, h.norm_eq_one, RCLike.ofReal_one, one_pow, one_mul]
    using hsum

end WeylSystem

end QuantumMechanics
