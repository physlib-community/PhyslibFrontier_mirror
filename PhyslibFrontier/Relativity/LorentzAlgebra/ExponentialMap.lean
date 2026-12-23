/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.ExponentialMap
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
/-!

# Exponentials of Lorentz generators that fix a four-vector

## i. Overview

Physlib shows that the exponential of an element of the Lorentz algebra is a restricted Lorentz
transformation (`lorentzAlgebra.exp_mem_restricted_lorentzGroup`). Here we add the infinitesimal
description of a little group. If a Lorentz generator annihilates a four-vector, then the finite
transformation it generates leaves that four-vector unchanged. So it lies in the little group of
the four-vector, its stabilizer in the restricted Lorentz group.

This is how the generators of the little group of a four-momentum, for example the components of
the Pauli–Lubanski vector, give elements of the little group itself.

## ii. Key results

- `lorentzAlgebra.exp_mem_stabilizer_of_mulVec_eq_zero` : a Lorentz generator that annihilates a
  four-vector exponentiates into the little group of that four-vector.

## iii. Table of contents

- A. Generators of a little group

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]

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

end lorentzAlgebra
