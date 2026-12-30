/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Special.TransverseMass
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.RapidityMomentum
/-!

# Four-momentum with a fixed transverse component

## i. Overview

The longitudinal energy and momentum depend on the transverse mass rather than
on the rest mass alone. We measure transverse momentum in mass units, dividing by
the speed of light. This keeps the transverse mass independent of the choice of units
for velocity. An imaginary half period reverses only the longitudinal motion and energy.

## ii. Key results

- `Lorentz.ComplexVector.minkowskiProduct_transverseRapidityMomentum_self` gives the shell.
- `Lorentz.ComplexVector.transverseRapidityMomentum_add_pi_mul_I` describes the reversal.

## iii. Table of contents

- A. Four-momentum at fixed transverse mass
- B. Real mass shell

## iv. References

* M. Tanabashi et al. (Particle Data Group), Review of Particle Physics (2018), “Kinematics”,
  [p. 1](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=1)
  (four-momentum and invariant mass). [ref: ParticleDataGroup:2018ovx]
* Wikipedia contributors, Rapidity, “Lorentz boost”,
  [Hyperbolic functions](https://en.wikipedia.org/wiki/Rapidity#Hyperbolic_functions)
  (the Lorentz factor and the product of that factor with velocity in units of the
  speed of light). [ref: wikipedia_rapidity]

The references describe real kinematics. Here the time component is energy divided
by the speed of light. We extend the hyperbolic functions to complex rapidity.

-/

@[expose] public section

namespace Lorentz.ComplexVector

noncomputable section

open scoped Real

/-!

## A. Four-momentum at fixed transverse mass

-/

variable (m q : ℝ)

/-- Momentum at longitudinal rapidity `z` with rest mass `m` and second spatial
component `q * c.val`, where `c` is the speed of light.
The longitudinal boost uses the real rapidity identities [ref: wikipedia_rapidity]
continued to complex rapidity. The invariant mass relation [ref: ParticleDataGroup:2018ovx]
sets the energy at zero rapidity through the transverse mass. -/
def transverseRapidityMomentum (c : SpeedOfLight) (m q : ℝ) (z : ℂ) : ComplexVector :=
  ⟨Sum.elim (fun _ => ↑(transverseMass m q * c.val) * Complex.cosh z)
    ![↑(transverseMass m q * c.val) * Complex.sinh z, ↑(q * c.val), 0]⟩

variable (c : SpeedOfLight) (z : ℂ)

lemma transverseRapidityMomentum_val : (transverseRapidityMomentum c m q z).val =
    Sum.elim (fun _ => ↑(transverseMass m q * c.val) * Complex.cosh z)
      ![↑(transverseMass m q * c.val) * Complex.sinh z, ↑(q * c.val), 0] := rfl

/-- Vanishing transverse momentum recovers longitudinal motion for nonnegative mass. -/
lemma transverseRapidityMomentum_zero {m : ℝ} (hm : 0 ≤ m) :
    transverseRapidityMomentum c m 0 z = rapidityMomentum c m z := by
  simp [transverseRapidityMomentum, transverseMass, Real.sqrt_sq hm, rapidityMomentum]

/-- Reversing the transverse component changes only the second spatial component. -/
lemma transverseRapidityMomentum_sub_neg :
    transverseRapidityMomentum c m q z - transverseRapidityMomentum c m (-q) z =
      (⟨Sum.elim (fun _ => 0) ![0, 2 * ↑(q * c.val), 0]⟩ : ComplexVector) := by
  apply ComplexVector.ext
  funext μ
  have sub_val (p r : ComplexVector) : (p - r).val μ = p.val μ - r.val μ := rfl
  rw [sub_val]
  cases μ with
  | inl => simp [transverseRapidityMomentum_val]
  | inr i => fin_cases i <;> simp [transverseRapidityMomentum_val, two_mul]

/-- Each four-momentum component is entire in rapidity. -/
lemma differentiable_transverseRapidityMomentum_val (μ : Fin 1 ⊕ Fin 3) :
    Differentiable ℂ fun z => (transverseRapidityMomentum c m q z).val μ := by
  cases μ with
  | inl => simp [transverseRapidityMomentum_val]
  | inr i => fin_cases i <;> simp [transverseRapidityMomentum_val]

/-- An imaginary half period in rapidity reverses energy and longitudinal momentum. -/
lemma transverseRapidityMomentum_add_pi_mul_I :
    transverseRapidityMomentum c m q (z + π * Complex.I) =
      -transverseRapidityMomentum c m (-q) z := by
  apply ComplexVector.ext
  funext μ
  cases μ with
  | inl => simp [neg_val_apply, transverseRapidityMomentum_val, Complex.cosh_add_pi_mul_I]
  | inr i => fin_cases i <;> simp [neg_val_apply, transverseRapidityMomentum_val,
      Complex.sinh_add_pi_mul_I]

/-- Opposite transverse components cancel in the total four-momentum. -/
lemma transverseRapidityMomentum_add_neg (n : ℝ) (w : ℂ) :
    transverseRapidityMomentum c m q z + transverseRapidityMomentum c n (-q) w =
      rapidityMomentum c (transverseMass m q) z + rapidityMomentum c (transverseMass n q) w := by
  apply ComplexVector.ext
  funext μ
  have add_val (p r : ComplexVector) : (p + r).val μ = p.val μ + r.val μ := rfl
  rw [add_val, add_val]
  cases μ with
  | inl => simp [transverseRapidityMomentum_val, rapidityMomentum_val]
  | inr i => fin_cases i <;> simp [transverseRapidityMomentum_val, rapidityMomentum_val]

/-- The rest mass fixes the invariant square even at complex longitudinal rapidity. -/
@[simp]
lemma minkowskiProduct_transverseRapidityMomentum_self :
    minkowskiProduct (transverseRapidityMomentum c m q z) (transverseRapidityMomentum c m q z) =
      ↑((m * c.val) ^ 2) := by
  have h := minkowskiProduct_rapidityMomentum_self c (transverseMass m q) z
  simp [minkowskiProduct_eq_val, transverseRapidityMomentum_val, rapidityMomentum_val,
    Fin.sum_univ_three, mul_pow, transverseMass_sq] at h ⊢
  linear_combination h

/-!

## B. Real mass shell

-/

/-- The four-momentum at real rapidity has no imaginary part. -/
@[simp]
lemma ofReal_realPart_transverseRapidityMomentum (x : ℝ) :
    ofReal (realPart (transverseRapidityMomentum c m q x)) =
      transverseRapidityMomentum c m q x := by
  apply ComplexVector.ext
  funext μ
  cases μ with
  | inl => simp [realPart_apply, transverseRapidityMomentum_val,
      ← Complex.ofReal_cosh]
  | inr i => fin_cases i <;> simp [realPart_apply, transverseRapidityMomentum_val,
      ← Complex.ofReal_sinh]

/-- For positive mass, real rapidity gives a positive-energy on-shell particle. -/
lemma realPart_transverseRapidityMomentum_mem_massShell {m : ℝ} (hm : 0 < m) (x : ℝ) :
    realPart (transverseRapidityMomentum c m q x) ∈ Vector.massShell c m := by
  refine ⟨Complex.ofReal_injective ?_, ?_⟩
  · rw [← minkowskiProduct_ofReal, ofReal_realPart_transverseRapidityMomentum,
      minkowskiProduct_transverseRapidityMomentum_self]
  · simpa [Vector.timeComponent, realPart_apply, transverseRapidityMomentum_val,
      ← Complex.ofReal_cosh]
      using mul_pos (mul_pos (transverseMass_pos q hm) c.pos) (Real.cosh_pos x)

end

end Lorentz.ComplexVector
