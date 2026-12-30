/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
public import PhyslibFrontier.ClassicalMechanics.IsLaxPairOn
/-!

# Lax representation of the harmonic oscillator

## i. Overview

We use the momentum and the displacement scaled by mass times angular frequency as the
independent entries of a traceless symmetric matrix. This extends the unit mass example
of Torrielli to arbitrary positive mass. The generator is constant in time.

The quadratic trace recovers the energy. Higher traces supply no independent charges.
The square of the Lax matrix is a scalar multiple of the identity.

## ii. Key results

- `ClassicalMechanics.HarmonicOscillator.isLaxPairOn_iff` identifies the Lax equation
  with Hamilton's equations in scalar coordinates.
- `ClassicalMechanics.HarmonicOscillator.trace_laxMatrix_sq` relates the quadratic trace
  to the Hamiltonian.

## iii. Table of contents

- A. Lax matrices and dynamics
- B. Trace invariants

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 3.1, equation (3.4)](https://arxiv.org/pdf/1606.02946#page=11).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

variable (S : HarmonicOscillator)

/-!

## A. Lax matrices and dynamics

-/

/-- The harmonic oscillator's Lax matrix at momentum `p` and displacement `q`. -/
def laxMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p, S.m * S.ω * q; S.m * S.ω * q, -p]

/-- The constant generator of the harmonic oscillator's Lax evolution. -/
def laxGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -S.ω / 2; S.ω / 2, 0]

/-- The spring constant equals the mass times the square of the angular frequency. -/
private lemma m_mul_ω_sq : S.m * S.ω ^ 2 = S.k := by
  rw [S.ω_sq, mul_div_cancel₀ _ S.m_ne_zero]

/-- The commutator of the harmonic oscillator’s generator and Lax matrix has the restoring force
in the upper-left entry and its negative in the lower-right entry. -/
lemma laxGenerator_mul_laxMatrix_sub (p q : ℝ) :
    S.laxGenerator * S.laxMatrix p q - S.laxMatrix p q * S.laxGenerator =
      S.laxMatrix (-S.k * q) (p / S.m) := by
  have hm := S.m_ne_zero
  rw [← S.m_mul_ω_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laxGenerator, laxMatrix] <;>
    field_simp <;> ring

/-- The harmonic oscillator's Lax equation is equivalent to Hamilton's equations for momentum
and displacement. -/
lemma isLaxPairOn_iff (p q : ℝ → ℝ) (s : Set ℝ) :
    IsLaxPairOn (fun t => S.laxMatrix (p t) (q t)) (fun _ => S.laxGenerator) s ↔
      ∀ t ∈ s, HasDerivAt p (-S.k * q t) t ∧ HasDerivAt q (p t / S.m) t := by
  simp only [IsLaxPairOn, S.laxGenerator_mul_laxMatrix_sub]
  constructor
  · intro h t ht
    refine ⟨h t ht 0 0, ?_⟩
    have hd : HasDerivAt (fun u => S.m * S.ω * q u) (S.m * S.ω * (p t / S.m)) t :=
      h t ht 0 1
    simpa [← mul_assoc, S.m_ne_zero, S.ω_ne_zero] using
      hd.const_mul (S.m * S.ω)⁻¹
  · intro h t ht i j
    obtain ⟨hp, hq⟩ := h t ht
    have hd := hq.const_mul (S.m * S.ω)
    fin_cases i <;> fin_cases j
    · exact hp
    · exact hd
    · exact hd
    · exact hp.neg

/-!

## B. Trace invariants

-/

lemma trace_laxMatrix (p q : ℝ) : (S.laxMatrix p q).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, laxMatrix]

/-- The square of the harmonic oscillator's Lax matrix is twice the mass times the energy
times the identity. -/
lemma laxMatrix_sq (τ : Time) (p q : EuclideanSpace ℝ (Fin 1)) :
    S.laxMatrix (p 0) (q 0) ^ 2 = (2 * S.m * S.hamiltonian τ p q) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hm := S.m_ne_zero
  rw [S.hamiltonian_eq, sq]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_one]
  rw [← S.m_mul_ω_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laxMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- The quadratic trace of the harmonic oscillator's Lax matrix equals four times the mass
times the energy. -/
lemma trace_laxMatrix_sq (τ : Time) (p q : EuclideanSpace ℝ (Fin 1)) :
    (S.laxMatrix (p 0) (q 0) ^ 2).trace = 4 * S.m * S.hamiltonian τ p q := by
  rw [S.laxMatrix_sq τ, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- For the harmonic oscillator, the trace of an even power of the Lax matrix is proportional
to the energy raised to half that power. -/
lemma trace_laxMatrix_pow_two_mul (τ : Time) (p q : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    (S.laxMatrix (p 0) (q 0) ^ (2 * n)).trace = (2 * S.m * S.hamiltonian τ p q) ^ n * 2 := by
  rw [pow_mul, S.laxMatrix_sq τ, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- All odd powers of the harmonic oscillator's Lax matrix are traceless. -/
lemma trace_laxMatrix_pow_two_mul_add_one (p q : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    (S.laxMatrix (p 0) (q 0) ^ (2 * n + 1)).trace = 0 := by
  rw [pow_succ, pow_mul, S.laxMatrix_sq (0 : Time), smul_pow, one_pow, smul_mul_assoc,
    one_mul, Matrix.trace_smul, S.trace_laxMatrix, smul_zero]

/-- The harmonic oscillator's Lax equation implies conservation of the Hamiltonian. -/
lemma hamiltonian_eq_of_isLaxPairOn (τ : Time) {p q : ℝ → EuclideanSpace ℝ (Fin 1)}
    {s : Set ℝ} (hs : Convex ℝ s)
    (h : IsLaxPairOn (fun t => S.laxMatrix (p t 0) (q t 0)) (fun _ => S.laxGenerator) s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    S.hamiltonian τ (p a) (q a) = S.hamiltonian τ (p b) (q b) := by
  have he := h.trace_pow_eq 2 hs ha hb
  rw [S.trace_laxMatrix_sq τ, S.trace_laxMatrix_sq τ] at he
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) S.m_ne_zero) he

end ClassicalMechanics.HarmonicOscillator
