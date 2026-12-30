/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationContinuousSpin
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationHelicity
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityBasis
/-!

# Helicity sectors of the zero-radius one-particle space

## i. Overview

At zero radius the internal circle still carries Fourier modes, but null rotations no longer
mix them. A wave function on the positive-energy light cone can occupy just one mode at every
momentum. The full Poincaré action preserves this condition, not just the little group of the
reference momentum. For integer label `n` and Fourier index `k` the resulting particle has
helicity `k - n / 2`. The helicities therefore run over the integers for even `n` and over the
half-odd-integers for odd `n`.

We use the same light-front boosts in both induced representations. The normalized internal
modes of `Lorentz.Vector.helicityBasis` make the embeddings isometric for any finite nonzero
rotation-invariant measure on the circle.

## ii. Key results

- `Lorentz.ISL2C.inducedHelicityMode` : the isometric embedding of a helicity sector.
- `Lorentz.ISL2C.inducedHelicityMode_inducedUnitaryRepresentationHelicity` : the embedding
  intertwines the Poincaré actions.
- `Lorentz.ISL2C.inner_inducedHelicityMode_eq_zero` : different sectors are orthogonal.
- `Lorentz.ISL2C.topologicalClosure_span_range_inducedHelicityMode_eq_top` : finite sums of
  helicity states approximate every zero-radius state.

## iii. Table of contents

- A. Embedding helicity states
- B. Closed invariant sectors
- C. Completeness

## iv. References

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

## A. Embedding helicity states

-/

/-- The isometric embedding of a helicity state into the zero-radius one-particle space.
The Fourier mode `k` for the integer label `n` carries helicity `k - n / 2`. -/
def inducedHelicityMode (k : ℤ) : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ₀ :=
  let T := (ContinuousLinearMap.id ℂ ℂ).smulRight (helicityBasis c ν hE.ne' n k)
  { T.compLpₗ 2 μ₀ with
    norm_map' := fun f => by
      refine Lp.norm_eq_norm_of_ae_eq ?_
      filter_upwards [T.coeFn_compLp f] with p hp
      rw [ContinuousLinearMap.compLpₗ_apply, hp, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, norm_smul,
        (helicityBasis c ν hE.ne' n).orthonormal.1 k, mul_one] }

/-- At almost every momentum the internal state of an embedded helicity state is its
normalized circle Fourier mode times the helicity amplitude. -/
lemma coeFn_inducedHelicityMode (k : ℤ) (f : Lp ℂ 2 μ₀) :
    inducedHelicityMode c hE n ν k f =ᵐ[μ₀] fun p => f p • helicityBasis c ν hE.ne' n k :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (helicityBasis c ν hE.ne' n k)).coeFn_compLp f

/-- The helicity embedding intertwines the Poincaré action with the zero-radius action. -/
lemma inducedHelicityMode_inducedUnitaryRepresentationHelicity (ℏ : ℝ) (k : ℤ) (g : ISL2C)
    (f : Lp ℂ 2 μ₀) :
    inducedHelicityMode c hE n ν k (inducedUnitaryRepresentationHelicity ℏ c hE (n - 2 * k) g f) =
      inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g
        (inducedHelicityMode c hE n ν k f) := by
  refine Lp.ext ?_
  have he := (coeFn_inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g
    (inducedHelicityMode c hE n ν k f)).trans
      (inducedRepresentation_ae_eq ℏ (lightFrontBoost c hE)
        (continuousSpinL2Representation c hE.ne' 0 n ν) g (coeFn_inducedHelicityMode c hE n ν k f))
  filter_upwards [he, coeFn_inducedHelicityMode c hE n ν k
    (inducedUnitaryRepresentationHelicity ℏ c hE (n - 2 * k) g f),
    coeFn_inducedUnitaryRepresentationHelicity ℏ c hE (n - 2 * k) g f] with p hp ha hb
  rw [hp, ha, hb, inducedRepresentation_apply, inducedRepresentation_apply]
  simp only [map_smul, helicityBasis_apply, continuousSpinL2Representation_zero_helicityMode,
    helicityRepresentation_apply, smul_eq_mul, smul_smul]
  ring_nf

/-!

## B. Closed invariant sectors

-/

/-- Distinct helicity sectors of the zero-radius one-particle space are orthogonal. -/
lemma inner_inducedHelicityMode_eq_zero {k l : ℤ} (hkl : k ≠ l) (f g : Lp ℂ 2 μ₀) :
    inner ℂ (inducedHelicityMode c hE n ν k f) (inducedHelicityMode c hE n ν l g) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_inducedHelicityMode c hE n ν k f,
    coeFn_inducedHelicityMode c hE n ν l g] with p hp hq
  rw [hp, hq, inner_smul_left, inner_smul_right,
    (helicityBasis c ν hE.ne' n).orthonormal.2 hkl, mul_zero, mul_zero]
  rfl

/-- Each helicity sector is closed in the zero-radius one-particle space. -/
lemma isClosed_range_inducedHelicityMode (k : ℤ) :
    IsClosed (Set.range (inducedHelicityMode c hE n ν k)) :=
  (inducedHelicityMode c hE n ν k).isometry.isClosedEmbedding.isClosed_range

/-- Every Poincaré transformation preserves each helicity sector at zero radius. -/
lemma inducedUnitaryRepresentationContinuousSpin_mem_range_inducedHelicityMode (ℏ : ℝ)
    (k : ℤ) (g : ISL2C) {F : Lp (Lp ℂ 2 ν) 2 μ₀}
    (hF : F ∈ Set.range (inducedHelicityMode c hE n ν k)) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE 0 n ν g F ∈
      Set.range (inducedHelicityMode c hE n ν k) := by
  obtain ⟨f, rfl⟩ := hF
  exact ⟨_, inducedHelicityMode_inducedUnitaryRepresentationHelicity c hE n ν ℏ k g f⟩

/-- Each helicity sector of the zero-radius one-particle space contains nonzero states. -/
lemma range_inducedHelicityMode_ne_bot (k : ℤ) :
    LinearMap.range (inducedHelicityMode c hE n ν k).toLinearMap ≠ ⊥ := by
  obtain ⟨f, hf⟩ := exists_ne (0 : Lp ℂ 2 μ₀)
  intro h
  have hm : inducedHelicityMode c hE n ν k f ∈
      LinearMap.range (inducedHelicityMode c hE n ν k).toLinearMap := ⟨f, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact hf ((inducedHelicityMode c hE n ν k).injective (hm.trans (map_zero _).symm))

/-- No single helicity sector exhausts the zero-radius representation. -/
lemma range_inducedHelicityMode_ne_top (k : ℤ) :
    LinearMap.range (inducedHelicityMode c hE n ν k).toLinearMap ≠ ⊤ := by
  obtain ⟨f, hf⟩ := exists_ne (0 : Lp ℂ 2 μ₀)
  intro h
  have hm : inducedHelicityMode c hE n ν (k + 1) f ∈
      LinearMap.range (inducedHelicityMode c hE n ν k).toLinearMap := by rw [h]; trivial
  obtain ⟨g, hg⟩ := hm
  have he := inner_inducedHelicityMode_eq_zero c hE n ν (show k ≠ k + 1 by omega) g f
  rw [LinearIsometry.coe_toLinearMap] at hg
  rw [hg, inner_self_eq_zero] at he
  exact hf ((inducedHelicityMode c hE n ν (k + 1)).injective (he.trans (map_zero _).symm))

/-!

## C. Completeness

-/

lemma inner_inducedHelicityMode_eq_inner_compLp (k : ℤ) (f : Lp ℂ 2 μ₀)
    (F : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inner ℂ (inducedHelicityMode c hE n ν k f) F =
      inner ℂ f ((innerSL ℂ (helicityBasis c ν hE.ne' n k)).compLp F) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℂ (helicityBasis c ν hE.ne' n k)).coeFn_compLp F,
    coeFn_inducedHelicityMode c hE n ν k f] with p hp hq
  rw [hq, hp, inner_smul_left, RCLike.inner_apply]
  exact mul_comm _ _

/-- A zero-radius state orthogonal to a helicity sector has no amplitude in that mode at
almost every momentum. -/
lemma ae_helicityBasis_repr_eq_zero_of_forall_inner_inducedHelicityMode_eq_zero (k : ℤ)
    {F : Lp (Lp ℂ 2 ν) 2 μ₀} (h : ∀ f, inner ℂ (inducedHelicityMode c hE n ν k f) F = 0) :
    ∀ᵐ p ∂μ₀, (helicityBasis c ν hE.ne' n).repr (F p) k = 0 := by
  let T := innerSL ℂ (helicityBasis c ν hE.ne' n k)
  have he : T.compLp F = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    exact (inner_inducedHelicityMode_eq_inner_compLp c hE n ν k (T.compLp F) F).symm.trans
      (h (T.compLp F))
  have ht := T.coeFn_compLp F
  rw [he] at ht
  filter_upwards [ht, Lp.coeFn_zero ℂ 2 μ₀] with p hp hz
  rw [HilbertBasis.repr_apply_apply]
  exact hp.symm.trans hz

/-- The helicity sectors together span a dense subspace of the zero-radius one-particle space. -/
lemma topologicalClosure_span_range_inducedHelicityMode_eq_top :
    (Submodule.span ℂ
      (⋃ k, Set.range (inducedHelicityMode c hE n ν k))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  have he : ∀ᵐ p ∂μ₀, ∀ k, (helicityBasis c ν hE.ne' n).repr (F p) k = 0 := by
    refine ae_all_iff.2 fun k =>
      ae_helicityBasis_repr_eq_zero_of_forall_inner_inducedHelicityMode_eq_zero c hE n ν k ?_
    intro f
    exact (Submodule.mem_orthogonal _ F).1 hF _
      (Submodule.subset_span (Set.mem_iUnion.2 ⟨k, f, rfl⟩))
  refine Lp.ext ?_
  filter_upwards [he, Lp.coeFn_zero (Lp ℂ 2 ν) 2 μ₀] with p hp hz
  rw [hz]
  apply (helicityBasis c ν hE.ne' n).repr.injective
  rw [Pi.zero_apply, map_zero]
  ext k
  exact hp k

/-- The zero-radius one-particle space is the Hilbert direct sum of its helicity sectors. -/
lemma isHilbertSum_inducedHelicityMode :
    IsHilbertSum ℂ (fun _ : ℤ => Lp ℂ 2 μ₀) (inducedHelicityMode c hE n ν) := by
  refine IsHilbertSum.mk (fun _ _ h => inner_inducedHelicityMode_eq_zero c hE n ν h) ?_
  rw [← topologicalClosure_span_range_inducedHelicityMode_eq_top c hE n ν]
  apply Submodule.topologicalClosure_mono
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨k, rfl⟩, f, rfl⟩
  exact Submodule.mem_iSup_of_mem k ⟨f, rfl⟩

end Lorentz.ISL2C
