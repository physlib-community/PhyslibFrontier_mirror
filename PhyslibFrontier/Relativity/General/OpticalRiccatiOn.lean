/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.RaychaudhuriInequality
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!

# Focusing from the optical Riccati equation

## i. Overview

In a parallel orthonormal frame on the screen transverse to a light ray, the optical
matrix describes how neighbouring rays separate. Its trace is the expansion. For a
twist-free beam the matrix is symmetric. The trace of the tidal matrix is the Ricci
curvature along the ray, nonnegative under the null energy condition in Einstein gravity.

We take the screen equation as input. In the geometric application the optical matrix
is the derivative of a Jacobi matrix multiplied on the right by its inverse. We need
only that the optical equation holds wherever the Jacobi determinant is nonzero.
The result does not construct Jacobi fields or assume a spacetime connection.

## ii. Key results

- `OpticalRiccatiOn.raychaudhuriInequality` : scalar comparison from the screen equation.
- `OpticalRiccatiOn.exists_det_eq_zero` : under null convergence, an initially converging
  twist-free beam cannot maintain an invertible Jacobi matrix through the focusing time
  of a shear-free vacuum beam with matching initial expansion and transverse dimension.

## iii. Table of contents

- A. Twist-free optical evolution
- B. Expansion and curvature
- C. Loss of rank

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Section 3.2, equations (3.5)–(3.7)](https://arxiv.org/pdf/2206.05939#page=12).
  [ref: steinbauer2022singularity]

-/

@[expose] public section

open Set Matrix

namespace GeneralRelativity

/-!

## A. Twist-free optical evolution

-/

/-- The twist-free optical Riccati equation for an optical matrix `B` and tidal matrix `R`
in a parallel screen frame over the affine parameter range `s`. -/
structure OpticalRiccatiOn {d : ℕ} (B R : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) : Prop where
  /-- The screen has positive dimension. -/
  dimension_pos : 0 < d
  /-- The beam has no twist. -/
  symmetric : ∀ t ∈ s, (B t).IsSymm
  /-- Each component of the optical matrix varies continuously. -/
  continuousOn : ∀ i j, ContinuousOn (fun t => B t i j) s
  /-- Tidal curvature and optical deformation determine the rate of deformation. -/
  equation : ∀ t ∈ interior s, ∀ i j,
    HasDerivAt (fun u => B u i j) ((-(B t * B t) - R t) i j) t

namespace OpticalRiccatiOn

variable {d : ℕ} {B R : ℝ → Matrix (Fin d) (Fin d) ℝ} {s u : Set ℝ} {t : ℝ}

lemma mono (h : OpticalRiccatiOn B R s) (hu : u ⊆ s) : OpticalRiccatiOn B R u :=
  ⟨h.dimension_pos, fun t ht => h.symmetric t (hu ht),
    fun i j => (h.continuousOn i j).mono hu,
    fun t ht => h.equation t (interior_mono hu ht)⟩

/-!

## B. Expansion and curvature

-/

/-- The rate of change of the expansion is minus the trace of the squared optical matrix
minus the tidal trace. -/
lemma hasDerivAt_trace (h : OpticalRiccatiOn B R s) (ht : t ∈ interior s) :
    HasDerivAt (fun u => (B u).trace) (-(B t * B t).trace - (R t).trace) t := by
  rw [← trace_neg, ← trace_sub]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i u => B u i i)
    (A' := fun i => (-(B t * B t) - R t) i i) fun i _ => h.equation t ht i i

/-- Nonnegative tidal trace implies the Raychaudhuri inequality for a twist-free beam. -/
lemma raychaudhuriInequality (h : OpticalRiccatiOn B R s)
    (hR : ∀ t ∈ interior s, 0 ≤ (R t).trace) :
    RaychaudhuriInequality d (fun t => (B t).trace) s where
  dimension_pos := h.dimension_pos
  continuousOn := continuousOn_finsetSum _ fun i _ => h.continuousOn i i
  differentiableOn := fun _ ht => (h.hasDerivAt_trace ht).differentiableAt.differentiableWithinAt
  deriv_le := by
    intro t ht
    rw [(h.hasDerivAt_trace ht).deriv, neg_div]
    refine (sub_le_self _ (hR t ht)).trans (neg_le_neg ?_)
    have hd : (0 : ℝ) < d := by exact_mod_cast h.dimension_pos
    rw [div_le_iff₀ hd, mul_comm]
    simpa only [Fintype.card_fin] using
      (h.symmetric t (interior_subset ht)).trace_sq_le_card_mul_trace_mul

/-!

## C. Loss of rank

-/

variable {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}

/-- Under null convergence, an initially converging beam cannot retain an invertible
Jacobi matrix under twist-free optical Riccati evolution through the focusing time of
a shear-free vacuum beam with matching initial expansion and transverse dimension. -/
lemma exists_det_eq_zero
    (h : OpticalRiccatiOn B R {t ∈ Icc a b | (A t).det ≠ 0})
    (hR : ∀ t ∈ Ioo a b, 0 ≤ (R t).trace) (hA : (A a).det ≠ 0)
    (ha : (B a).trace < 0) (hb : a - d / (B a).trace ≤ b) :
    ∃ t ∈ Ioc a (a - d / (B a).trace), (A t).det = 0 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.dimension_pos
  have hab : a < a - d / (B a).trace := by
    linarith only [div_neg_of_pos_of_neg hd ha]
  by_contra! hn
  have he : OpticalRiccatiOn B R (Icc a (a - d / (B a).trace)) := by
    apply h.mono
    intro t ht
    refine ⟨⟨ht.1, ht.2.trans hb⟩, ?_⟩
    rcases ht.1.eq_or_lt with heq | hlt
    · exact heq ▸ hA
    · exact hn t ⟨hlt, ht.2⟩
  have hi := he.raychaudhuriInequality fun t ht => by
    rw [interior_Icc] at ht
    exact hR t ⟨ht.1, ht.2.trans_le hb⟩
  exact (lt_irrefl _) (hi.lt_sub_div ha hab.le)

end OpticalRiccatiOn

end GeneralRelativity
