/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
/-!

# Composing `Lp` functions with operators

## i. Overview

A continuous linear map `L` from `E` to itself acts on `Lp E p μ` by composition, as
`L.compLpL p μ`. This action is a ring homomorphism from the continuous linear maps on `E` to those
on `Lp E p μ`. The identity goes to the identity, and a composition of two maps goes to the
composition of their actions. It is also continuous, since the operator norm of `L.compLpL p μ` is
at most that of `L`. So it commutes with the exponential series. For example, the exponential of a
matrix, acting pointwise on vector-valued `L²` functions, is the exponential of the pointwise
action of the matrix.

## ii. Key results

- `ContinuousLinearMap.id_compLpL` : the identity acts as the identity.
- `ContinuousLinearMap.comp_compLpL` : a composition acts as the composition of the actions.
- `ContinuousLinearMap.exp_compLpL` : the exponential acts as the exponential of the action.

## iii. Table of contents

- A. Composition with the identity and with a composition
- B. The exponential

## iv. References

* Wikipedia, Matrix exponential, the exponential as the power series `∑ X ^ k / k!`, which converges
  in every Banach algebra. <https://en.wikipedia.org/wiki/Matrix_exponential>.
  [ref: wikipedia_matrix_exponential]
* Wikipedia, Lp space, section Lp spaces and Lebesgue integrals, the space `Lp` as functions up to
  equality almost everywhere.
  <https://en.wikipedia.org/wiki/Lp_space#Lp_spaces_and_Lebesgue_integrals>.
  [ref: wikipedia_lp_space]

-/

@[expose] public section

namespace ContinuousLinearMap

open MeasureTheory

variable {α 𝕜 E : Type*} {m : MeasurableSpace α} {p : ENNReal} [Fact (1 ≤ p)] {μ : Measure α}
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-!

## A. Composition with the identity and with a composition

-/

/-- Composing with the identity map is the identity on `Lp E p μ`. -/
@[simp]
lemma id_compLpL : (ContinuousLinearMap.id 𝕜 E).compLpL p μ = ContinuousLinearMap.id 𝕜 _ := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_compLpL (ContinuousLinearMap.id 𝕜 E) f] with a ha
  rw [ha, id_apply, id_apply]

/-- Composing with `L.comp L'` is composing with `L'` and then with `L`. -/
lemma comp_compLpL (L L' : E →L[𝕜] E) :
    (L.comp L').compLpL p μ = (L.compLpL p μ).comp (L'.compLpL p μ) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_compLpL (L.comp L') f, coeFn_compLpL L (L'.compLpL p μ f),
    coeFn_compLpL L' f] with a h1 h2 h3
  rw [h1, comp_apply, comp_apply, h2, h3]

/-!

## B. The exponential

-/

/-- Composing `Lp E p μ` functions with the exponential `NormedSpace.exp L` of a continuous linear
map `L` is the exponential of composing them with `L`. -/
lemma exp_compLpL [CompleteSpace E] (L : E →L[𝕜] E) :
    (NormedSpace.exp L).compLpL p μ = NormedSpace.exp (L.compLpL p μ) := by
  let φ : (E →L[𝕜] E) →+* (Lp E p μ →L[𝕜] Lp E p μ) :=
    { toFun L := L.compLpL p μ
      map_one' := id_compLpL
      map_mul' L L' := comp_compLpL L L'
      map_zero' := by
        ext1 f
        refine Lp.ext ?_
        filter_upwards [coeFn_compLpL (0 : E →L[𝕜] E) f, Lp.coeFn_zero E p μ] with a h1 h2
        rw [h1, zero_apply, zero_apply, h2, Pi.zero_apply]
      map_add' L L' := add_compLpL L L' }
  have hφ : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun L => by
    rw [one_mul]
    exact norm_compLpL_le L
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := 𝕜) φ hφ L
    ((NormedSpace.expSeries_radius_eq_top 𝕜 (E →L[𝕜] E)).symm ▸ edist_lt_top _ _)

end ContinuousLinearMap
