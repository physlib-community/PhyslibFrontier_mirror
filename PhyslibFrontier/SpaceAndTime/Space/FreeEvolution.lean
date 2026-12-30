/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import PhyslibFrontier.SpaceAndTime.Space.OccupationCovariance
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# The free time evolution of phase-space vectors

## i. Overview

Take `n` harmonic oscillators with frequencies `ε_i`, in units with `ħ = 1`, and the Hamiltonian
`∑ i, ε_i (Q_i² + P_i²)/2`. A phase-space vector `x = (q, p)` in `ℝⁿ × ℝⁿ` labels the field
`q·Q + p·P`. In the Heisenberg picture this field at time `t` is the field of another phase-space
vector. That vector is obtained by rotating each pair `(q_i, p_i)` by the angle `ε_i t`. This is the
free time evolution of phase-space vectors. In the complex coordinates `q_i + i p_i` it multiplies
by `e^{i ε_i t}`.

The rotation preserves the symplectic form, so it respects the commutation relations. It also
preserves the covariance of oscillators with given occupation numbers, so these states are
stationary.

## ii. Key results

- `Space.freeEvolution` : the free time evolution of phase-space vectors.
- `Space.freeEvolution_add` : evolving for two times in turn is evolving for their sum.
- `Space.symplecticForm_freeEvolution` : it preserves the symplectic form.
- `Space.occupationCovariance_freeEvolution` : it preserves the covariance for given occupation
  numbers.

## iii. Table of contents

- A. The evolution
- B. The symplectic form and the covariance

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, part (11) (the free dynamics, which maps the Weyl operator of
  `z` to that of `e^{ith} z`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace Space

noncomputable section

open Real

variable {n : ℕ}

/-!

## A. The evolution

-/

/-- The free time evolution of the phase-space vectors of `n` oscillators with frequencies `ε_i`.
After the time `t`, each pair `(q_i, p_i)` is rotated by the angle `ε_i t`. -/
def freeEvolution (ε : Fin n → ℝ) (t : ℝ) : (Space n × Space n) ≃ₗ[ℝ] (Space n × Space n) where
  toFun x := (⟨fun i => cos (ε i * t) * x.1 i - sin (ε i * t) * x.2 i⟩,
    ⟨fun i => sin (ε i * t) * x.1 i + cos (ε i * t) * x.2 i⟩)
  invFun x := (⟨fun i => cos (ε i * t) * x.1 i + sin (ε i * t) * x.2 i⟩,
    ⟨fun i => cos (ε i * t) * x.2 i - sin (ε i * t) * x.1 i⟩)
  map_add' x y := by
    ext i <;> simp [Space.add_apply] <;> ring
  map_smul' c x := by
    ext i <;> simp [Space.smul_apply] <;> ring
  left_inv x := by
    ext i <;> simp only
    · linear_combination x.1 i * sin_sq_add_cos_sq (ε i * t)
    · linear_combination x.2 i * sin_sq_add_cos_sq (ε i * t)
  right_inv x := by
    ext i <;> simp only
    · linear_combination x.1 i * sin_sq_add_cos_sq (ε i * t)
    · linear_combination x.2 i * sin_sq_add_cos_sq (ε i * t)

/-- The position coefficient of oscillator `i` after the time `t`. -/
lemma freeEvolution_apply_fst (ε : Fin n → ℝ) (t : ℝ) (x : Space n × Space n) (i : Fin n) :
    (freeEvolution ε t x).1 i = cos (ε i * t) * x.1 i - sin (ε i * t) * x.2 i := rfl

/-- The momentum coefficient of oscillator `i` after the time `t`. -/
lemma freeEvolution_apply_snd (ε : Fin n → ℝ) (t : ℝ) (x : Space n × Space n) (i : Fin n) :
    (freeEvolution ε t x).2 i = sin (ε i * t) * x.1 i + cos (ε i * t) * x.2 i := rfl

/-- A phase-space vector evolves continuously in time under the free dynamics. -/
@[fun_prop]
lemma continuous_freeEvolution (ε : Fin n → ℝ) (x : Space n × Space n) :
    Continuous fun t => freeEvolution ε t x := by
  refine Continuous.prodMk (mk_continuous.comp ?_) (mk_continuous.comp ?_) <;>
    apply continuous_pi <;> intro i <;> fun_prop

/-- Evolving for no time changes nothing. -/
@[simp]
lemma freeEvolution_zero (ε : Fin n → ℝ) (x : Space n × Space n) : freeEvolution ε 0 x = x := by
  ext i <;> simp [freeEvolution_apply_fst, freeEvolution_apply_snd]

/-- Evolving for a time `t` and then for a time `s` is evolving for the time `s + t`. -/
lemma freeEvolution_add (ε : Fin n → ℝ) (s t : ℝ) (x : Space n × Space n) :
    freeEvolution ε (s + t) x = freeEvolution ε s (freeEvolution ε t x) := by
  ext i <;> simp only [freeEvolution_apply_fst, freeEvolution_apply_snd, mul_add, cos_add,
    sin_add] <;> ring

/-!

## B. The symplectic form and the covariance

-/

/-- The free evolution preserves the symplectic form. -/
lemma symplecticForm_freeEvolution (ε : Fin n → ℝ) (t : ℝ) (x y : Space n × Space n) :
    symplecticForm n (freeEvolution ε t x) (freeEvolution ε t y) = symplecticForm n x y := by
  simp only [symplecticForm_apply, inner_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [freeEvolution_apply_fst, freeEvolution_apply_snd]
  linear_combination (x.1 i * y.2 i - x.2 i * y.1 i) * sin_sq_add_cos_sq (ε i * t)

/-- The free evolution preserves the covariance of oscillators with mean occupation numbers `ρ`. -/
lemma occupationCovariance_freeEvolution (ρ : Fin n → NNReal) (ε : Fin n → ℝ) (t : ℝ)
    (x y : Space n × Space n) :
    occupationCovariance ρ (freeEvolution ε t x) (freeEvolution ε t y) =
      occupationCovariance ρ x y := by
  simp only [occupationCovariance_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [freeEvolution_apply_fst, freeEvolution_apply_snd]
  linear_combination (1 + 2 * (ρ i : ℝ)) * (x.1 i * y.1 i + x.2 i * y.2 i) *
    sin_sq_add_cos_sq (ε i * t)

/-- The free evolution preserves the vacuum covariance. -/
lemma vacuumCovariance_freeEvolution (ε : Fin n → ℝ) (t : ℝ) (x y : Space n × Space n) :
    vacuumCovariance n (freeEvolution ε t x) (freeEvolution ε t y) = vacuumCovariance n x y := by
  rw [← occupationCovariance_zero, occupationCovariance_freeEvolution]

end

end Space
