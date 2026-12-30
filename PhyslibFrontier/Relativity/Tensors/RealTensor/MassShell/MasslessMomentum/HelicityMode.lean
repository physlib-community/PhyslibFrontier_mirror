/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Fourier.Circle
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.ContinuousSpinL2Rep
/-!

# Helicity modes at zero continuous-spin radius

## i. Overview

At zero radius the null rotations act trivially on the circle of directions. Each Fourier
mode therefore carries a helicity representation of the lifted massless little group.
`Lorentz.Vector.helicityMode` embeds its complex amplitude in the space of square-integrable
states for a finite nonzero rotation-invariant measure. For mode number `k` and integer label
`n` the helicity label is `n - 2 * k`. Thus the physical helicity is `k - n / 2`.
The modes give integer helicities for even labels and half-odd-integer helicities for odd labels.

## ii. Key results

- `Lorentz.Vector.coeFn_helicityMode` : the wave function is the amplitude times the integer
  power of the direction.
- `Lorentz.Vector.helicityMode_helicityRepresentation` : the embedding intertwines the two
  little-group actions.
- `Lorentz.Vector.inner_helicityMode_eq_zero` : distinct modes are orthogonal.
- `Lorentz.Vector.range_helicityMode_ne_top` : each mode spans a proper subspace.
- `Lorentz.Vector.topologicalClosure_span_range_helicityMode_eq_top` : the modes span a dense
  subspace of the zero-radius representation.

## iii. Table of contents

- A. Embedding a helicity amplitude
- B. Closed invariant lines
- C. Completeness of the helicity modes

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, the zero and nonzero orbits for the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup MeasureTheory

/-!

## A. Embedding a helicity amplitude

-/

variable {c : SpeedOfLight} {E : ℝ} {ν : Measure Circle} [ν.IsMulLeftInvariant]
  [IsFiniteMeasure ν]

variable (c ν) in
/-- The embedding of a helicity amplitude as a Fourier mode of the zero-radius representation.
The integer label `n` and the mode number `k` give helicity `k - n / 2`. -/
def helicityMode (hE : E ≠ 0) (n k : ℤ) :
    Representation.IntertwiningMap (helicityRepresentation c hE (n - 2 * k))
      (continuousSpinL2Representation c hE 0 n ν) where
  toLinearMap := LinearMap.toSpanSingleton ℂ _
    (continuousSpinL2RepresentationEquiv c ν hE 0 n k (Lp.const 2 ν 1))
  isIntertwining' A := by
    set f := continuousSpinL2RepresentationEquiv c ν hE 0 n k (Lp.const 2 ν 1)
    have hf : ⇑f =ᵐ[ν] fun u => (u : ℂ) ^ k :=
      coeFn_continuousSpinL2RepresentationEquiv_const_one hE 0 n k
    have h := (coeFn_continuousSpinL2Representation hE 0 n A f).trans
      (continuousSpinRepresentation_ae_eq hE 0 n A hf)
    rw [continuousSpinRepresentation_zero_apply_zpow] at h
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul (helicityRepresentation c hE (n - 2 * k) A a) f,
      Lp.coeFn_smul a (continuousSpinL2Representation c hE 0 n ν A f), hf, h]
      with u h1 h2 h3 h4
    simp only [h1, h2, Pi.smul_apply, h3, h4]
    simp only [helicityRepresentation_apply, smul_eq_mul]
    ring

lemma helicityMode_apply (hE : E ≠ 0) (n k : ℤ) (a : ℂ) :
    helicityMode c ν hE n k a =
      a • continuousSpinL2RepresentationEquiv c ν hE 0 n k (Lp.const 2 ν 1) := rfl

/-- The wave function of a helicity mode is its amplitude times a power of the direction. -/
lemma coeFn_helicityMode (hE : E ≠ 0) (n k : ℤ) (a : ℂ) :
    helicityMode c ν hE n k a =ᵐ[ν] fun u => a * (u : ℂ) ^ k := by
  rw [helicityMode_apply]
  filter_upwards [Lp.coeFn_smul a
    (continuousSpinL2RepresentationEquiv c ν hE 0 n k (Lp.const 2 ν 1)),
    coeFn_continuousSpinL2RepresentationEquiv_const_one (c := c) (ν := ν) hE 0 n k] with u h1 h2
  simp only [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- At zero continuous-spin radius each Fourier mode transforms under the little group by
its helicity character. -/
lemma helicityMode_helicityRepresentation (hE : E ≠ 0) (n k : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (a : ℂ) :
    helicityMode c ν hE n k (helicityRepresentation c hE (n - 2 * k) A a) =
      continuousSpinL2Representation c hE 0 n ν A (helicityMode c ν hE n k a) :=
  Representation.IntertwiningMap.isIntertwining _ _ _ A a

/-- At zero radius the little group multiplies each mode by its helicity phase factor. -/
lemma continuousSpinL2Representation_zero_helicityMode (hE : E ≠ 0) (n k : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (a : ℂ) :
    continuousSpinL2Representation c hE 0 n ν A (helicityMode c ν hE n k a) =
      (helicityPhase c hE A : ℂ) ^ (n - 2 * k) • helicityMode c ν hE n k a := by
  rw [← helicityMode_helicityRepresentation, helicityRepresentation_apply,
    helicityMode_apply, helicityMode_apply, smul_smul]

/-- The norm of a helicity mode scales with the modulus of its amplitude. -/
lemma norm_helicityMode (hE : E ≠ 0) (n k : ℤ) (a : ℂ) :
    ‖helicityMode c ν hE n k a‖ = ‖a‖ * ‖Lp.const 2 ν (1 : ℂ)‖ := by
  rw [helicityMode_apply, norm_smul, norm_continuousSpinL2RepresentationEquiv]

/-- Distinct helicity modes of the same zero-radius representation are orthogonal. -/
lemma inner_helicityMode_eq_zero (hE : E ≠ 0) (n : ℤ) {k l : ℤ} (hkl : k ≠ l) (a b : ℂ) :
    inner ℂ (helicityMode c ν hE n k a) (helicityMode c ν hE n l b) = 0 := by
  by_contra h
  apply hkl
  suffices n - 2 * k = n - 2 * l by omega
  apply helicityRepresentation_injective (c := c) hE
  refine MonoidHom.ext fun A => LinearMap.ext fun x => ?_
  set f := helicityMode c ν hE n k a
  set g := helicityMode c ν hE n l b
  have key := continuousSpinL2Representation_zero_helicityMode (c := c) (ν := ν) hE n
  have he := inner_continuousSpinL2Representation (c := c) hE 0 n A f g
  rw [key, key, inner_smul_left, inner_smul_right] at he
  have hu := inner_continuousSpinL2Representation (c := c) hE 0 n A f f
  rw [key, inner_smul_left, inner_smul_right] at hu
  have hf : f ≠ 0 := by
    intro hf
    exact h (by rw [hf, inner_zero_left])
  have eq (r s t : ℂ) (ht : t ≠ 0) (heq : r * (s * t) = t) : r * s = 1 := by
    exact mul_right_cancel₀ ht (by rw [mul_assoc, heq, one_mul])
  rw [helicityRepresentation_apply, helicityRepresentation_apply]
  congr 1
  exact mul_left_cancel₀
    ((map_ne_zero _).2 (zpow_ne_zero _ (Circle.coe_ne_zero (helicityPhase c hE A))))
    ((eq _ _ _ (inner_self_ne_zero.mpr hf) hu).trans (eq _ _ _ h he).symm)

/-!

## B. Closed invariant lines

-/

lemma isClosed_range_helicityMode (hE : E ≠ 0) (n k : ℤ) :
    IsClosed ((helicityMode c ν hE n k).range.toSubmodule : Set (Lp ℂ 2 ν)) :=
  (LinearMap.range (helicityMode c ν hE n k).toLinearMap).isClosed_of_finiteDimensional

variable [NeZero ν]

/-- A helicity amplitude is determined by its Fourier mode. -/
lemma helicityMode_injective (hE : E ≠ 0) (n k : ℤ) :
    Function.Injective (helicityMode c ν hE n k) := by
  intro a b hab
  have ha := coeFn_helicityMode (c := c) (ν := ν) hE n k a
  rw [hab] at ha
  obtain ⟨u, hu⟩ := (ha.symm.trans (coeFn_helicityMode hE n k b)).exists
  exact mul_right_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero u)) hu

/-- At zero continuous-spin radius each Fourier mode carries a one-dimensional representation
of the little group. -/
lemma finrank_range_helicityMode (hE : E ≠ 0) (n k : ℤ) :
    Module.finrank ℂ (helicityMode c ν hE n k).range.toSubmodule = 1 := by
  have h : Function.Injective (helicityMode c ν hE n k).toLinearMap :=
    helicityMode_injective hE n k
  exact (LinearMap.finrank_range_of_inj h).trans (Module.finrank_self ℂ)

lemma range_helicityMode_ne_bot (hE : E ≠ 0) (n k : ℤ) :
    (helicityMode c ν hE n k).range.toSubmodule ≠ ⊥ := by
  intro h
  have hm : helicityMode c ν hE n k 1 ∈ (helicityMode c ν hE n k).range.toSubmodule :=
    ⟨1, rfl⟩
  rw [h, Submodule.mem_bot, ← map_zero (helicityMode c ν hE n k)] at hm
  exact one_ne_zero (helicityMode_injective hE n k hm)

/-- No single helicity mode fills the zero-radius state space. -/
lemma range_helicityMode_ne_top (hE : E ≠ 0) (n k : ℤ) :
    (helicityMode c ν hE n k).range.toSubmodule ≠ ⊤ := by
  intro h
  have hm : helicityMode c ν hE n (k + 1) 1 ∈ (helicityMode c ν hE n k).range.toSubmodule :=
    by rw [h]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Representation.IntertwiningMap.mem_range _ _
    (helicityMode c ν hE n k) _).mp hm
  have hz := inner_helicityMode_eq_zero (c := c) (ν := ν) hE n (show k ≠ k + 1 by omega) a 1
  rw [ha, inner_self_eq_zero, ← map_zero (helicityMode c ν hE n (k + 1))] at hz
  exact one_ne_zero (helicityMode_injective hE n (k + 1) hz)

/-!

## C. Completeness of the helicity modes

-/

omit [NeZero ν] in
/-- The unit-amplitude helicity modes form a complete orthogonal system. -/
lemma topologicalClosure_span_range_helicityMode_eq_top (hE : E ≠ 0) (n : ℤ) :
    (Submodule.span ℂ (Set.range fun k =>
      helicityMode c ν hE n k 1)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  refine Lp.ext ((Circle.ae_eq_zero_of_forall_integral_zpow_mul_eq_zero
    ((Lp.memLp f).integrable (by norm_num)) ?_).trans (Lp.coeFn_zero _ _ _).symm)
  intro k
  have hk := (Submodule.mem_orthogonal _ f).1 hf _ (Submodule.subset_span ⟨-k, rfl⟩)
  rw [L2.inner_def] at hk
  refine Eq.trans (integral_congr_ae ?_) hk
  filter_upwards [coeFn_helicityMode (c := c) (ν := ν) hE n (-k) 1] with u hu
  simp only [hu, one_mul, RCLike.inner_apply, ← Circle.coe_zpow]
  rw [← Circle.coe_inv_eq_conj, zpow_neg, inv_inv, mul_comm]

/-- Normalizing the helicity modes gives an orthonormal system for any finite nonzero
rotation-invariant circle measure. -/
lemma orthonormal_helicityMode (hE : E ≠ 0) (n : ℤ) :
    Orthonormal ℂ (fun k => helicityMode c ν hE n k (‖Lp.const 2 ν (1 : ℂ)‖ : ℂ)⁻¹) := by
  refine ⟨fun k => ?_, fun _ _ h => inner_helicityMode_eq_zero hE n h _ _⟩
  have h : Lp.const 2 ν (1 : ℂ) ≠ 0 := by
    intro h
    have he := Lp.coeFn_const 2 ν (1 : ℂ)
    rw [h] at he
    obtain ⟨u, hu⟩ := (he.symm.trans (Lp.coeFn_zero _ _ _)).exists
    exact one_ne_zero hu
  rw [norm_helicityMode, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [NeZero ν] in
lemma topologicalClosure_span_range_helicityMode_eq_top_of_ne_zero (hE : E ≠ 0) (n : ℤ)
    {a : ℂ} (ha : a ≠ 0) :
    (Submodule.span ℂ (Set.range fun k => helicityMode c ν hE n k a)).topologicalClosure = ⊤ := by
  apply top_le_iff.mp
  rw [← topologicalClosure_span_range_helicityMode_eq_top (c := c) (ν := ν) hE n]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  beta_reduce
  rw [← inv_mul_cancel₀ ha, ← smul_eq_mul a⁻¹ a, map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨k, rfl⟩

end Vector

end Lorentz
