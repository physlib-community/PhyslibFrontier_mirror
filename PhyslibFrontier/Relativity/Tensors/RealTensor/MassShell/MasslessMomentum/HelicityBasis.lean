/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityMode
/-!

# Helicity decomposition at zero continuous-spin radius

## i. Overview

At zero radius a square-integrable state on the circle is a superposition of states of
sharp helicity. For the integer label `n`, mode number `k` has helicity `k - n / 2`.
The lifted little group acts separately on each amplitude. The norm squared of a state
is the sum of the squared moduli of these amplitudes. The series converges in the Hilbert
space norm, not necessarily at every direction on the circle.

## ii. Key results

- `Lorentz.Vector.helicityBasis` : the normalized Fourier modes as a Hilbert basis.
- `Lorentz.Vector.helicityBasis_repr_apply` : helicity amplitudes as Fourier integrals.
- `Lorentz.Vector.hasSum_helicityBasis_repr` : reconstruction from the amplitudes.
- `Lorentz.Vector.helicityBasis_repr_continuousSpinL2Representation_zero` : the little-group
  action on each amplitude is the helicity representation.
- `Lorentz.Vector.forall_continuousSpinL2Representation_zero_eq_smul_iff` : each allowed
  helicity occurs once.

## iii. Table of contents

- A. Normalized helicity modes
- B. The little group in the helicity basis

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, the orbits of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Wikipedia, Parseval's identity, section Generalization of the Pythagorean theorem.
  <https://en.wikipedia.org/wiki/Parseval%27s_identity#Generalization_of_the_Pythagorean_theorem>.
  [ref: wikipedia_parseval_identity]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open SL2C LorentzGroup MeasureTheory

/-!

## A. Normalized helicity modes

-/

variable {c : SpeedOfLight} {E : ℝ} {ν : Measure Circle} [ν.IsMulLeftInvariant]
  [IsFiniteMeasure ν] [NeZero ν]

variable (c ν) in
/-- The Hilbert basis of definite helicity for the zero-radius little-group representation.
Each mode has unit norm for the chosen rotation-invariant measure on the circle. -/
def helicityBasis (hE : E ≠ 0) (n : ℤ) : HilbertBasis ℤ ℂ (Lp ℂ 2 ν) :=
  HilbertBasis.mk (orthonormal_helicityMode (c := c) (ν := ν) hE n)
    (topologicalClosure_span_range_helicityMode_eq_top_of_ne_zero hE n (by
      intro h
      have hne := (orthonormal_helicityMode (c := c) (ν := ν) hE n).ne_zero 0
      simp only [h, map_zero, ne_eq, not_true_eq_false] at hne)).ge

lemma helicityBasis_apply (hE : E ≠ 0) (n k : ℤ) :
    helicityBasis c ν hE n k = helicityMode c ν hE n k (‖Lp.const 2 ν (1 : ℂ)‖ : ℂ)⁻¹ := by
  rw [helicityBasis, HilbertBasis.coe_mk]

/-- A helicity amplitude is the overlap with the corresponding normalized Fourier mode. -/
lemma helicityBasis_repr_apply (hE : E ≠ 0) (n : ℤ) (f : Lp ℂ 2 ν) (k : ℤ) :
    (helicityBasis c ν hE n).repr f k =
      (‖Lp.const 2 ν (1 : ℂ)‖ : ℂ)⁻¹ * ∫ u, (u : ℂ) ^ (-k) * f u ∂ν := by
  rw [HilbertBasis.repr_apply_apply, helicityBasis_apply, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_helicityMode (c := c) (ν := ν) hE n k
    (‖Lp.const 2 ν (1 : ℂ)‖ : ℂ)⁻¹] with u hu
  simp only [hu, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Circle.coe_zpow,
    ← Circle.coe_inv_eq_conj, zpow_neg]
  simp only [Circle.coe_inv]
  ring

/-- A zero-radius state is the norm-convergent sum of its helicity components. -/
lemma hasSum_helicityBasis_repr (hE : E ≠ 0) (n : ℤ) (f : Lp ℂ 2 ν) :
    HasSum (fun k => helicityMode c ν hE n k
      ((helicityBasis c ν hE n).repr f k / (‖Lp.const 2 ν (1 : ℂ)‖ : ℂ))) f := by
  simpa only [helicityBasis_apply, helicityMode_apply, smul_smul, div_eq_mul_inv] using
    (helicityBasis c ν hE n).hasSum_repr f

/-- The squared moduli of the helicity amplitudes sum to the squared norm of the state. -/
lemma tsum_norm_helicityBasis_repr_sq (hE : E ≠ 0) (n : ℤ) (f : Lp ℂ 2 ν) :
    ∑' k, ‖(helicityBasis c ν hE n).repr f k‖ ^ 2 = ‖f‖ ^ 2 := by
  simp only [HilbertBasis.repr_apply_apply, HilbertBasis.tsum_norm_inner_sq]

/-!

## B. The little group in the helicity basis

-/

/-- At zero radius the little group acts on each Fourier coefficient by its helicity
representation. -/
lemma helicityBasis_repr_continuousSpinL2Representation_zero (hE : E ≠ 0) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Lp ℂ 2 ν) (k : ℤ) :
    (helicityBasis c ν hE n).repr (continuousSpinL2Representation c hE 0 n ν A f) k =
      helicityRepresentation c hE (n - 2 * k) A ((helicityBasis c ν hE n).repr f k) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, helicityBasis_apply,
    helicityRepresentation_apply, ← inner_continuousSpinL2Representation hE 0 n A⁻¹,
    Representation.inv_self_apply, continuousSpinL2Representation_zero_helicityMode,
    inner_smul_left, map_inv, ← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, inv_zpow, inv_inv]
  rfl

/-- A state of definite helicity has no amplitude in modes of other helicities. -/
lemma helicityBasis_repr_eq_zero_of_ne (hE : E ≠ 0) (n l : ℤ) {f : Lp ℂ 2 ν}
    (hf : ∀ A, continuousSpinL2Representation c hE 0 n ν A f =
      (helicityPhase c hE A : ℂ) ^ l • f) {k : ℤ} (hk : n - 2 * k ≠ l) :
    (helicityBasis c ν hE n).repr f k = 0 := by
  by_contra h
  apply hk
  apply helicityRepresentation_injective (c := c) hE
  refine MonoidHom.ext fun A => LinearMap.ext fun x => ?_
  have he := helicityBasis_repr_continuousSpinL2Representation_zero (c := c) hE n A f k
  rw [hf, map_smul, FunLike.coe_smul, Pi.smul_apply, helicityRepresentation_apply,
    smul_eq_mul] at he
  rw [helicityRepresentation_apply, helicityRepresentation_apply, mul_right_cancel₀ h he]

/-- Each helicity in the zero-radius representation occurs with multiplicity one. -/
lemma forall_continuousSpinL2Representation_zero_eq_smul_iff (hE : E ≠ 0) (n k : ℤ)
    (f : Lp ℂ 2 ν) :
    (∀ A, continuousSpinL2Representation c hE 0 n ν A f =
      (helicityPhase c hE A : ℂ) ^ (n - 2 * k) • f) ↔
      ∃ a : ℂ, f = a • helicityBasis c ν hE n k := by
  constructor
  · intro hf
    refine ⟨(helicityBasis c ν hE n).repr f k, ?_⟩
    refine ((helicityBasis c ν hE n).hasSum_repr f).tsum_eq.symm.trans ?_
    refine tsum_eq_single k fun l hl => ?_
    rw [helicityBasis_repr_eq_zero_of_ne hE n (n - 2 * k) hf (by omega), _root_.zero_smul]
  · rintro ⟨a, rfl⟩ A
    rw [helicityBasis_apply, map_smul, continuousSpinL2Representation_zero_helicityMode,
      smul_comm]

end Vector

end Lorentz
