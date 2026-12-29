/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.ExponentialMap
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Normed.Algebra.Exponential
public import PhyslibFrontier.Relativity.LorentzAlgebra.Basis
/-!

# Exponentials of Lorentz generators

## i. Overview

Physlib shows that the exponential of an element of the Lorentz algebra is a restricted Lorentz
transformation (`lorentzAlgebra.exp_mem_restricted_lorentzGroup`). Here we add the infinitesimal
description of a little group. If a Lorentz generator annihilates a four-vector, then the finite
transformation it generates leaves that four-vector unchanged. So it lies in the little group of
the four-vector, its stabilizer in the restricted Lorentz group.

This is how the generators of the little group of a four-momentum, for example the components of
the Pauli–Lubanski vector, give elements of the little group itself.

We also compute the exponential of the rotation generator `J_i` about the axis `i` (Physlib's
`rotation i`) in closed form. The relation `J_i³ = -J_i` collects the exponential series into a
sine and a cosine. This is Rodrigues' formula `exp(θ J_i) = 1 + sin θ J_i + (1 - cos θ) J_i²`,
the rotation by the angle `θ` about the axis. The same formula holds for the rotation generator
`∑ i, u i • J_i` about any unit vector `u`, since its cube is again minus itself.

In the same way, the boost generator `K_i` along the axis `i` (Physlib's `boost i`) satisfies
`K_i³ = K_i`. Its exponential is `exp(η K_i) = 1 + sinh η K_i + (cosh η - 1) K_i²`. This is the
boost of rapidity `η` along the axis. It takes a particle at rest to one moving along the positive
axis `i` with velocity `tanh η` times the speed of light. Physlib's velocity-parametrised boosts
`LorentzGroup.boost i (tanh η)` start out in the opposite sense: their tangent at `η = 0` is
`-K_i` (`lorentzAlgebra.hasDerivAt_boost_tanh_zero`).

## ii. Key results

- `lorentzAlgebra.exp_mem_stabilizer_of_mulVec_eq_zero` : a Lorentz generator that annihilates a
  four-vector exponentiates into the little group of that four-vector.
- `lorentzAlgebra.exp_smul_rotation` : Rodrigues' formula for the rotation by the angle `θ`
  about a coordinate axis.
- `lorentzAlgebra.exp_smul_sum_smul_rotation` : Rodrigues' formula for the rotation by the angle
  `θ` about any unit vector.
- `lorentzAlgebra.exp_smul_boost` : the boost of rapidity `η` along a coordinate axis.

## iii. Table of contents

- A. Generators of a little group
- B. Rotations about an axis
- C. Boosts along a coordinate axis

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the rotation
  matrix as the exponential of its generator).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia contributors, Lorentz transformation, subsection Lie group SO+(3,1) (the boost of
  rapidity `ζ` as `exp(-ζ K)`, expanded into a hyperbolic sine and cosine; there the boost is of
  the frame, hence the sign).
  <https://en.wikipedia.org/wiki/Lorentz_transformation#Lie_group_SO+(3,1)>.
  [ref: wikipedia_lorentz_transformation]

-/

@[expose] public section

open Matrix

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

namespace lorentzAlgebra

/-!

## A. Generators of a little group

-/

/-- A Lorentz generator that annihilates a four-vector generates Lorentz transformations that
leave the four-vector unchanged: its exponential lies in the little group of the four-vector.
Every power of the generator past the zeroth annihilates the four-vector, so only the identity
term of the exponential series acts on it. -/
lemma exp_mem_stabilizer_of_mulVec_eq_zero (A : lorentzAlgebra) {p : Lorentz.Vector 3}
    (h : A.1 *ᵥ p.val = 0) :
    (⟨⟨NormedSpace.exp A.1, exp_mem_lorentzGroup A⟩, exp_mem_restricted_lorentzGroup A⟩ :
      LorentzGroup.restricted 3) ∈ MulAction.stabilizer (LorentzGroup.restricted 3) p := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A.1).map
    (AddMonoidHom.mk' (fun M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ => M *ᵥ p.val)
      fun M N => add_mulVec M N p.val) (continuous_id.matrix_mulVec continuous_const)
  have hexp : NormedSpace.exp A.1 *ᵥ p.val = p.val := by
    refine hs.unique ((hasSum_ite_eq 0 p.val).congr_fun fun n => ?_)
    rcases n with _ | n
    · simp
    · simp [smul_mulVec, pow_succ, ← mulVec_mulVec, h]
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Lorentz.Vector.smul_eq_mulVec]
  exact congrArg Lorentz.Vector.mk hexp

/-!

## B. Rotations about an axis

-/

/-- Rodrigues' formula: the finite transformation generated by the rotation generator `J_i` with
the angle `θ` is `exp(θ J_i) = 1 + sin θ J_i + (1 - cos θ) J_i²`. This is the rotation by `θ` about
the axis `i`. The odd powers of `J_i` are `± J_i` and the even powers past the zeroth are
`± J_i²`, so the exponential series collects into the series of the sine and of the cosine. -/
lemma exp_smul_rotation (i : Fin 3) (θ : ℝ) :
    NormedSpace.exp (θ • rotation i).1 =
      1 + Real.sin θ • (rotation i).1 + (1 - Real.cos θ) • (rotation i).1 ^ 2 :=
  NormedSpace.exp_smul_of_pow_three_eq_neg (rotation_pow_three i) θ

/-- Let `u` be a unit vector and `K = ∑ i, u i • J_i` the rotation generator about `u`. The
rotation by the angle `θ` about `u` is `exp(θ K) = 1 + sin θ K + (1 - cos θ) K²`. This is
Rodrigues' formula. -/
lemma exp_smul_sum_smul_rotation {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    NormedSpace.exp (θ • ∑ i, u i • rotation i).1 =
      1 + Real.sin θ • (∑ i, u i • rotation i).1 +
        (1 - Real.cos θ) • (∑ i, u i • rotation i).1 ^ 2 :=
  NormedSpace.exp_smul_of_pow_three_eq_neg (sum_smul_rotation_pow_three hu) θ

/-!

## C. Boosts along a coordinate axis

-/

/-- The finite transformation generated by the boost generator `K_i` with the rapidity `η` is
`exp(η K_i) = 1 + sinh η K_i + (cosh η - 1) K_i²`. It mixes the time direction with the axis `i`
by `cosh η` and `sinh η`, and fixes the other axes. It takes a particle at rest to one moving along
the positive axis `i` with rapidity `η`. The odd powers of `K_i` are `K_i` and the even powers past
the zeroth are `K_i²`, so the exponential series collects into the series of the hyperbolic sine
and cosine. -/
lemma exp_smul_boost (i : Fin 3) (η : ℝ) :
    NormedSpace.exp (η • boost i).1 =
      1 + Real.sinh η • (boost i).1 + (Real.cosh η - 1) • (boost i).1 ^ 2 :=
  NormedSpace.exp_smul_of_pow_three_eq_self (boost_pow_three i) η

end lorentzAlgebra
