/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-!

# Four-momentum at complex rapidity

## i. Overview

We parametrize motion along the first spatial axis by complex rapidity. Real rapidity
selects the positive-energy sheet for positive mass. Translating the rapidity by an
imaginary half period reverses the four-momentum without leaving the complex shell.

## ii. Key results

- `Lorentz.ComplexVector.minkowskiProduct_rapidityMomentum` gives the relative rapidity law.
- `Lorentz.ComplexVector.rapidityMomentum_add_pi_mul_I` reverses the momentum.

## iii. Table of contents

- A. Longitudinal motion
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

## A. Longitudinal motion

-/

/-- Four-momentum of a particle of mass `m` at rapidity `z` along the first spatial axis,
with speed of light `c`.
This extends the real four-momentum [ref: ParticleDataGroup:2018ovx] to complex `z`
using the hyperbolic parametrization of a boost [ref: wikipedia_rapidity]. -/
def rapidityMomentum (c : SpeedOfLight) (m : ℝ) (z : ℂ) : ComplexVector :=
  ⟨Sum.elim (fun _ => ↑(m * c.val) * Complex.cosh z)
    ![↑(m * c.val) * Complex.sinh z, 0, 0]⟩

variable (c : SpeedOfLight) (m n : ℝ) (z w : ℂ)

lemma rapidityMomentum_val : (rapidityMomentum c m z).val =
    Sum.elim (fun _ => ↑(m * c.val) * Complex.cosh z)
      ![↑(m * c.val) * Complex.sinh z, 0, 0] := rfl

/-- Each four-momentum component is entire in rapidity. -/
lemma differentiable_rapidityMomentum_val (μ : Fin 1 ⊕ Fin 3) :
    Differentiable ℂ fun z => (rapidityMomentum c m z).val μ := by
  cases μ with
  | inl => simp [rapidityMomentum_val]
  | inr i => fin_cases i <;> simp [rapidityMomentum_val]

/-- An imaginary half period in rapidity reverses the four-momentum. -/
lemma rapidityMomentum_add_pi_mul_I :
    rapidityMomentum c m (z + π * Complex.I) = -rapidityMomentum c m z := by
  apply ComplexVector.ext
  funext μ
  cases μ with
  | inl => simp [neg_val_apply, rapidityMomentum_val, Complex.cosh_add_pi_mul_I]
  | inr i => fin_cases i <;> simp [neg_val_apply, rapidityMomentum_val, Complex.sinh_add_pi_mul_I]

/-- The Minkowski product of collinear four-momenta depends on the rapidities only
through the hyperbolic cosine of their difference. -/
lemma minkowskiProduct_rapidityMomentum :
    minkowskiProduct (rapidityMomentum c m z) (rapidityMomentum c n w) =
      ↑(m * c.val) * ↑(n * c.val) * Complex.cosh (z - w) := by
  simp [minkowskiProduct_eq_val, rapidityMomentum_val, Fin.sum_univ_three, Complex.cosh_sub]
  ring

/-- A particle stays on its complex mass shell at every rapidity. -/
@[simp]
lemma minkowskiProduct_rapidityMomentum_self :
    minkowskiProduct (rapidityMomentum c m z) (rapidityMomentum c m z) =
      ↑((m * c.val) ^ 2) := by
  simp [minkowskiProduct_rapidityMomentum, sq]

/-!

## B. Real mass shell

-/

/-- The four-momentum at real rapidity has no imaginary part. -/
@[simp]
lemma ofReal_realPart_rapidityMomentum (x : ℝ) :
    ofReal (realPart (rapidityMomentum c m x)) = rapidityMomentum c m x := by
  apply ComplexVector.ext
  funext μ
  cases μ with
  | inl => simp [realPart_apply, rapidityMomentum_val, ← Complex.ofReal_cosh]
  | inr i => fin_cases i <;> simp [realPart_apply, rapidityMomentum_val, ← Complex.ofReal_sinh]

/-- For positive mass, real rapidity gives a positive-energy on-shell particle. -/
lemma realPart_rapidityMomentum_mem_massShell {m : ℝ} (hm : 0 < m) (x : ℝ) :
    realPart (rapidityMomentum c m x) ∈ Vector.massShell c m := by
  refine ⟨Complex.ofReal_injective ?_, ?_⟩
  · rw [← minkowskiProduct_ofReal, ofReal_realPart_rapidityMomentum,
      minkowskiProduct_rapidityMomentum_self]
  · simpa [Vector.timeComponent, realPart_apply, rapidityMomentum_val, ← Complex.ofReal_cosh]
      using mul_pos (mul_pos hm c.pos) (Real.cosh_pos x)

end

end Lorentz.ComplexVector
