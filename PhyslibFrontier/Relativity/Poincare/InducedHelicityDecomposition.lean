/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedHelicityMode
/-!

# Resolving a zero-radius state into helicities

## i. Overview

At zero radius the continuous-spin construction yields a tower of massless helicities.
The integer label `n` fixes the tower. Its mode of Fourier index `k` has helicity `k - n / 2`.
The amplitude in each mode is itself a one-particle state on the positive-energy light cone.
The decomposition below identifies the full space with the Hilbert direct sum of these spaces.
Thus any square-summable family of amplitudes specifies a state, with convergence in norm
independent of the order of summation.

For a normalized state the squared norms of the amplitudes are the probabilities of the
helicities. Each amplitude transforms under its own induced helicity representation.
In particular every Poincaré transformation in the cover preserves these probabilities.

## ii. Key results

- `Lorentz.ISL2C.inducedHelicityDecomposition` : the unitary change to helicity amplitudes.
- `Lorentz.ISL2C.coeFn_inducedHelicityDecomposition` : the internal Fourier coefficient.
- `Lorentz.ISL2C.hasSum_inducedHelicityMode_inducedHelicityDecomposition` : reconstruction.
- `Lorentz.ISL2C.hasSum_norm_inducedHelicityDecomposition_sq` : Parseval's identity.
- `Lorentz.ISL2C.inducedHelicityDecomposition_inducedUnitaryRepresentationContinuousSpin` :
  the action in each helicity sector.

## iii. Table of contents

- A. Helicity amplitudes
- B. Reconstruction and probabilities
- C. The Poincaré action

## iv. References

* Wikipedia contributors, Parseval's identity, Generalization of the Pythagorean theorem.
  <https://en.wikipedia.org/wiki/Parseval%27s_identity#Generalization_of_the_Pythagorean_theorem>.
  [ref: wikipedia_parseval_identity]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, induction, and section 3.3, the massless little group orbits.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1> and
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory
open scoped Lorentz.Vector

variable (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (n : ℤ) (ν : Measure Circle)
  [ν.IsMulLeftInvariant] [IsFiniteMeasure ν] [NeZero ν]

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-!

## A. Helicity amplitudes

-/

/-- The unitary decomposition of the zero-radius representation into helicity states.
For integer label `n` the component at Fourier index `k` has helicity `k - n / 2`. -/
def inducedHelicityDecomposition : Lp (Lp ℂ 2 ν) 2 μ₀ ≃ₗᵢ[ℂ] lp (fun _ : ℤ => Lp ℂ 2 μ₀) 2 :=
  (isHilbertSum_inducedHelicityMode c hE n ν).linearIsometryEquiv

/-- The inverse helicity decomposition maps a family of amplitudes supported in one mode
  to the corresponding helicity state embedded in that sector of the zero-radius
  one-particle space. -/
lemma inducedHelicityDecomposition_symm_single (k : ℤ) (f : Lp ℂ 2 μ₀) :
    (inducedHelicityDecomposition c hE n ν).symm (lp.single 2 k f) =
      inducedHelicityMode c hE n ν k f :=
  (isHilbertSum_inducedHelicityMode c hE n ν).linearIsometryEquiv_symm_apply_single f

lemma inducedHelicityDecomposition_inducedHelicityMode (k : ℤ) (f : Lp ℂ 2 μ₀) :
    inducedHelicityDecomposition c hE n ν (inducedHelicityMode c hE n ν k f) = lp.single 2 k f := by
  rw [← inducedHelicityDecomposition_symm_single, LinearIsometryEquiv.apply_symm_apply]

/-- A state belongs to a given helicity sector exactly when all other amplitudes vanish. -/
lemma mem_range_inducedHelicityMode_iff_forall_inducedHelicityDecomposition_eq_zero
    (F : Lp (Lp ℂ 2 ν) 2 μ₀) (k : ℤ) :
    F ∈ Set.range (inducedHelicityMode c hE n ν k) ↔
      ∀ l, l ≠ k → inducedHelicityDecomposition c hE n ν F l = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ l hl
    rw [inducedHelicityDecomposition_inducedHelicityMode, lp.single_apply_ne _ _ _ hl]
  · intro h
    refine ⟨inducedHelicityDecomposition c hE n ν F k, ?_⟩
    apply (inducedHelicityDecomposition c hE n ν).injective
    rw [inducedHelicityDecomposition_inducedHelicityMode]
    ext1
    funext l
    by_cases hl : l = k
    · subst l
      rw [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hl, h l hl]

/-- The overlap with an embedded helicity state depends only on the matching amplitude. -/
lemma inner_inducedHelicityMode (k : ℤ) (f : Lp ℂ 2 μ₀) (F : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inner ℂ (inducedHelicityMode c hE n ν k f) F =
      inner ℂ f (inducedHelicityDecomposition c hE n ν F k) := by
  rw [← (inducedHelicityDecomposition c hE n ν).inner_map_map,
    inducedHelicityDecomposition_inducedHelicityMode, lp.inner_single_left]

/-- At almost every momentum the helicity amplitude is the corresponding internal Fourier
coefficient. -/
lemma coeFn_inducedHelicityDecomposition (F : Lp (Lp ℂ 2 ν) 2 μ₀) (k : ℤ) :
    inducedHelicityDecomposition c hE n ν F k =ᵐ[μ₀]
      fun p => (helicityBasis c ν hE.ne' n).repr (F p) k := by
  let T := innerSL ℂ (helicityBasis c ν hE.ne' n k)
  have he : inducedHelicityDecomposition c hE n ν F k = T.compLp F := by
    refine ext_inner_left ℂ fun f => ?_
    rw [← inner_inducedHelicityMode, inner_inducedHelicityMode_eq_inner_compLp]
  rw [he]
  simp only [HilbertBasis.repr_apply_apply]
  exact T.coeFn_compLp F

/-!

## B. Reconstruction and probabilities

-/

/-- Every square-summable family of helicity states gives a norm-convergent superposition. -/
lemma hasSum_inducedHelicityMode (f : lp (fun _ : ℤ => Lp ℂ 2 μ₀) 2) :
    HasSum (fun k => inducedHelicityMode c hE n ν k (f k))
      ((inducedHelicityDecomposition c hE n ν).symm f) :=
  (isHilbertSum_inducedHelicityMode c hE n ν).hasSum_linearIsometryEquiv_symm f

/-- The helicity components sum in norm to the original zero-radius state. -/
lemma hasSum_inducedHelicityMode_inducedHelicityDecomposition (F : Lp (Lp ℂ 2 ν) 2 μ₀) :
    HasSum (fun k => inducedHelicityMode c hE n ν k
      (inducedHelicityDecomposition c hE n ν F k)) F := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    hasSum_inducedHelicityMode c hE n ν (inducedHelicityDecomposition c hE n ν F)

/-- The overlap of two zero-radius states is the sum of their overlaps in each helicity. -/
lemma hasSum_inner_inducedHelicityDecomposition (F G : Lp (Lp ℂ 2 ν) 2 μ₀) :
    HasSum (fun k => inner ℂ (inducedHelicityDecomposition c hE n ν F k)
      (inducedHelicityDecomposition c hE n ν G k)) (inner ℂ F G) := by
  rw [← (inducedHelicityDecomposition c hE n ν).inner_map_map F G]
  exact lp.hasSum_inner _ _

/-- The squared norms of the helicity amplitudes sum to the squared norm of the state. -/
lemma hasSum_norm_inducedHelicityDecomposition_sq (F : Lp (Lp ℂ 2 ν) 2 μ₀) :
    HasSum (fun k => ‖inducedHelicityDecomposition c hE n ν F k‖ ^ 2) (‖F‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp) (inducedHelicityDecomposition c hE n ν F)

/-!

## C. The Poincaré action

-/

/-- At zero radius each amplitude transforms under its own induced helicity representation. -/
lemma inducedHelicityDecomposition_inducedUnitaryRepresentationContinuousSpin (ℏ : ℝ)
    (g : ISL2C) (F : Lp (Lp ℂ 2 ν) 2 μ₀) (k : ℤ) :
    inducedHelicityDecomposition c hE n ν
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g F) k =
    inducedUnitaryRepresentationHelicity ℏ c hE (n - 2 * k) g
      (inducedHelicityDecomposition c hE n ν F k) := by
  refine ext_inner_left ℂ fun f => ?_
  rw [← inner_inducedHelicityMode,
    ← inner_inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g⁻¹,
    Representation.inv_self_apply, ← inducedHelicityMode_inducedUnitaryRepresentationHelicity,
    inner_inducedHelicityMode, ← inner_inducedUnitaryRepresentationHelicity ℏ c hE (n - 2 * k) g,
    Representation.self_inv_apply]

/-- At zero radius Poincaré transformations preserve the probability of each helicity
in a normalized state. -/
lemma norm_inducedHelicityDecomposition_inducedUnitaryRepresentationContinuousSpin (ℏ : ℝ)
    (g : ISL2C) (F : Lp (Lp ℂ 2 ν) 2 μ₀) (k : ℤ) :
    ‖inducedHelicityDecomposition c hE n ν
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g F) k‖ =
      ‖inducedHelicityDecomposition c hE n ν F k‖ := by
  rw [inducedHelicityDecomposition_inducedUnitaryRepresentationContinuousSpin,
    norm_inducedUnitaryRepresentationHelicity]

/-- At zero radius the separately transformed helicity components sum in norm to the
transformed state. -/
lemma hasSum_inducedHelicityMode_inducedUnitaryRepresentationHelicity (ℏ : ℝ) (g : ISL2C)
    (F : Lp (Lp ℂ 2 ν) 2 μ₀) :
    HasSum (fun k => inducedHelicityMode c hE n ν k
      (inducedUnitaryRepresentationHelicity ℏ c hE (n - 2 * k) g
        (inducedHelicityDecomposition c hE n ν F k)))
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g F) := by
  simpa only [inducedHelicityDecomposition_inducedUnitaryRepresentationContinuousSpin] using
    hasSum_inducedHelicityMode_inducedHelicityDecomposition c hE n ν
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g F)

end Lorentz.ISL2C
