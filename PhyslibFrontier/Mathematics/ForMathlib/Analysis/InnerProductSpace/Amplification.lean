/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Amplifications of bounded operators

## i. Overview

A bounded operator on a Hilbert space acts on a finite family of vectors, seen as an element of
the direct sum of copies of the space, by acting on each member of the family. This is the
amplification of the operator. Amplifications are the standard tool for turning statements about
finitely many vectors into statements about single vectors.

## ii. Key results

- `ContinuousLinearMap.amplification` : the amplification of an operator.
- `ContinuousLinearMap.adjoint_amplification` : the amplification of the adjoint is the adjoint of
  the amplification.
- `ContinuousLinearMap.amplificationOrbit` : the amplification applied to a fixed family, as a
  linear function of the operator.

## iii. Table of contents

- A. The amplification of an operator
- B. The amplification applied to a fixed family

## iv. References

* Wikipedia, Direct sum of modules, section Direct sum of Hilbert spaces (the direct sum of a finite
  family of Hilbert spaces).
  <https://en.wikipedia.org/wiki/Direct_sum_of_modules#Direct_sum_of_Hilbert_spaces>.
  [ref: wikipedia_direct_sum_of_modules]

-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-! ## A. The amplification of an operator -/

/-- The operator on families of vectors, indexed by `ι`, that acts as a given operator on each
member of the family. -/
noncomputable def amplification (ι : Type*) (a : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => a ∘L PiLp.proj 2 (fun _ : ι => H) i

@[simp] lemma amplification_apply (a : H →L[ℂ] H) (v : PiLp 2 (fun _ : ι => H)) (i : ι) :
    amplification ι a v i = a (v i) := rfl

lemma amplification_mul (a b : H →L[ℂ] H) :
    amplification ι (a * b) = amplification ι a * amplification ι b := rfl

variable [CompleteSpace H]

/-- The amplification of the adjoint of an operator is the adjoint of its amplification. -/
lemma adjoint_amplification [Fintype ι] (a : H →L[ℂ] H) :
    (amplification ι a).adjoint = amplification ι (star a) := by
  refine ((eq_adjoint_iff _ _).mpr fun v w => ?_).symm
  simp only [PiLp.inner_apply, amplification_apply]
  exact Finset.sum_congr rfl fun i _ => adjoint_inner_left a (w i) (v i)

/-! ## B. The amplification applied to a fixed family -/

/-- The amplification of an operator applied to a fixed family of vectors, as a linear function of
the operator. -/
noncomputable def amplificationOrbit (x : ι → H) : (H →L[ℂ] H) →ₗ[ℂ] PiLp 2 (fun _ : ι => H) where
  toFun a := amplification ι a (WithLp.toLp 2 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ContinuousLinearMap
