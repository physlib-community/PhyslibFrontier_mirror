/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.Space.FreeEvolution
public import PhyslibFrontier.SpaceAndTime.Space.VacuumCovariance
/-!

# The Araki–Woods map of phase spaces

## i. Overview

Take `n` oscillators together with `n` further oscillators, their mirror modes. The phase-space
vectors of the oscillators are `x = (q, p)` in `ℝⁿ × ℝⁿ`, and those of the doubled system are in
`ℝⁿ⁺ⁿ × ℝⁿ⁺ⁿ`. For real weights `a_i` and `b_i`, the Araki–Woods map is the linear map
`(q, p) ↦ ((a q, b q), (a p, -b p))`.
Here `a q` has the components `a_i q_i`, and the others are formed in the same way. So oscillator
`i` and its mirror mode carry copies of `(q_i, p_i)`, with the momentum of the mirror mode reversed.

The reversed momentum makes the mirror modes count negatively in the symplectic form. Take the
images of two vectors under the Araki–Woods maps with the weights `a`, `b` and `c`, `d`. In their
symplectic form, oscillator `i` has the weight `a_i c_i - b_i d_i`. In the vacuum covariance of one
image with itself, both modes add, and oscillator `i` has the weight `a_i² + b_i²`. The Araki–Woods
representations of the canonical commutation relations are built from these maps.

## ii. Key results

- `Space.arakiWoodsMap` : the linear map from the phase space of `n` oscillators to that of the
  doubled system.
- `Space.symplecticForm_arakiWoodsMap` : the symplectic form of two images.
- `Space.vacuumCovariance_arakiWoodsMap_self` : the vacuum covariance of an image with itself.

## iii. Table of contents

- A. The map
- B. The symplectic form and the vacuum covariance

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (1) and (2) (the weights of the two copies of the
  one-particle space in the left and right Araki–Woods representations),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace Space

noncomputable section

variable {n : ℕ}

/-!

## A. The map

-/

/-- The linear map `(q, p) ↦ ((a q, b q), (a p, -b p))` from the phase space of `n` oscillators to
the phase space of `n` oscillators and their `n` mirror modes. The real numbers `a_i` and `b_i` are
the weights of oscillator `i` and of its mirror mode, and `a q` has the components `a_i q_i`. -/
def arakiWoodsMap (a b : Fin n → ℝ) :
    Space n × Space n →ₗ[ℝ] Space (n + n) × Space (n + n) where
  toFun x := (⟨Fin.append (fun i => a i * x.1 i) fun i => b i * x.1 i⟩,
    ⟨Fin.append (fun i => a i * x.2 i) fun i => -(b i * x.2 i)⟩)
  map_add' x y := by
    ext i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [-Fin.natAdd_eq_addNat] <;> ring
  map_smul' c x := by
    ext i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [-Fin.natAdd_eq_addNat] <;> ring

lemma arakiWoodsMap_apply_fst (a b : Fin n → ℝ) (x : Space n × Space n) (i : Fin (n + n)) :
    (arakiWoodsMap a b x).1 i =
      Fin.append (fun j => a j * x.1 j) (fun j => b j * x.1 j) i := rfl

lemma arakiWoodsMap_apply_snd (a b : Fin n → ℝ) (x : Space n × Space n) (i : Fin (n + n)) :
    (arakiWoodsMap a b x).2 i =
      Fin.append (fun j => a j * x.2 j) (fun j => -(b j * x.2 j)) i := rfl

/-!

## B. The symplectic form and the vacuum covariance

-/

/-- The symplectic form of the doubled system, for the images of two phase-space vectors `x` and `y`
under the Araki–Woods maps with the weights `a`, `b` and `c`, `d`. The mirror modes count
negatively. -/
lemma symplecticForm_arakiWoodsMap (a b c d : Fin n → ℝ) (x y : Space n × Space n) :
    symplecticForm (n + n) (arakiWoodsMap a b x) (arakiWoodsMap c d y) =
      ∑ i, (a i * c i - b i * d i) * (x.1 i * y.2 i - x.2 i * y.1 i) := by
  simp only [symplecticForm_apply, inner_eq_sum, Fin.sum_univ_add, arakiWoodsMap_apply_fst,
    arakiWoodsMap_apply_snd, Fin.append_left, Fin.append_right,
    ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The vacuum covariance of the doubled system, for the image of a phase-space vector `x` under
the Araki–Woods map with the weights `a` and `b`. The mirror modes add to the fluctuations. -/
lemma vacuumCovariance_arakiWoodsMap_self (a b : Fin n → ℝ) (x : Space n × Space n) :
    vacuumCovariance (n + n) (arakiWoodsMap a b x) (arakiWoodsMap a b x) =
      ∑ i, (a i ^ 2 + b i ^ 2) * (x.1 i * x.1 i + x.2 i * x.2 i) := by
  simp only [vacuumCovariance_apply, inner_eq_sum, Fin.sum_univ_add, arakiWoodsMap_apply_fst,
    arakiWoodsMap_apply_snd, Fin.append_left, Fin.append_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Free evolution gives the same result before or after applying the Araki–Woods map when
the mirror modes rotate backwards. -/
lemma freeEvolution_arakiWoodsMap (ε a b : Fin n → ℝ) (t : ℝ) (x : Space n × Space n) :
    freeEvolution (Fin.append ε (-ε)) t (arakiWoodsMap a b x) =
      arakiWoodsMap a b (freeEvolution ε t x) := by
  ext i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [freeEvolution_apply_fst, freeEvolution_apply_snd, arakiWoodsMap_apply_fst,
      arakiWoodsMap_apply_snd, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul,
      Real.cos_neg, Real.sin_neg] <;> ring

end

end Space
