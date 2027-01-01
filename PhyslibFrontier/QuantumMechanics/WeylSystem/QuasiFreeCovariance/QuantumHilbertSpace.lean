/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PhyslibFrontier.QuantumMechanics.WeylSystem.QuasiFreeCovariance.Basic
/-!

# The Hilbert space of a quasi-free covariance

## i. Overview

The overlaps that the displaced states `W(x) Ω` of a quasi-free state must have form a positive
semidefinite kernel. So there is a Hilbert space spanned by vectors with these overlaps. This is
the Hilbert space of the Gelfand–Naimark–Segal construction of the state. It is built here through
Mathlib's reproducing kernel Hilbert spaces.

## ii. Key results

- `WeylSystem.QuasiFreeCovariance.QuantumHilbertSpace` : the Hilbert space of a covariance.
- `WeylSystem.QuasiFreeCovariance.displacedVacuum` : the vector standing for the displaced state
  `W(y) Ω`.
- `WeylSystem.QuasiFreeCovariance.inner_displacedVacuum` : the inner products of these vectors are
  the overlaps.
- `WeylSystem.QuasiFreeCovariance.denseRange_linearCombination_displacedVacuum` : these vectors
  span a dense subspace.

## iii. Table of contents

- A. The Hilbert space
- B. The displaced vacua

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]
* Wikipedia contributors, Gelfand–Naimark–Segal construction, section The GNS construction.
  <https://en.wikipedia.org/wiki/Gelfand%E2%80%93Naimark%E2%80%93Segal_construction#The_GNS_construction>.
  [ref: wikipedia_gns_construction]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

namespace WeylSystem

open Complex Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace QuasiFreeCovariance

variable {ω : LinearMap.BilinForm ℝ V} (η : QuasiFreeCovariance ω)

/-!

## A. The Hilbert space

-/

/-- The overlaps of the displaced states `W(x) Ω` of the quasi-free state `Ω` with covariance `η`,
as the kernel of a reproducing kernel Hilbert space. -/
def kernel (η : QuasiFreeCovariance ω) : Matrix V V (ℂ →L[ℂ] ℂ) :=
  fun x y => η.overlap x y • ContinuousLinearMap.id ℂ ℂ

lemma kernel_apply (x y : V) : η.kernel x y = η.overlap x y • ContinuousLinearMap.id ℂ ℂ := rfl

instance : Fact η.kernel.PosSemidef := by
  refine ⟨RKHS.posSemidef_iff_re_sum_kernel.2 ⟨?_, fun f => ?_⟩⟩
  · ext x y
    simp [kernel_apply, ContinuousLinearMap.star_eq_adjoint, ← η.conj_overlap x y]
  have h := η.sum_overlap_nonneg (ι := f.support) (fun i => i.1.1) fun i => f i * i.1.2
  rw [RCLike.re_to_complex]
  refine (Complex.nonneg_iff.1 h).1.trans_eq (congrArg Complex.re ?_)
  rw [Finsupp.sum, ← Finset.sum_coe_sort f.support]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum, ← Finset.sum_coe_sort f.support]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kernel_apply, smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply,
    smul_eq_mul, map_mul, η.conj_overlap]
  ring

/-- The Hilbert space of the quasi-free state with covariance `η`. -/
abbrev QuantumHilbertSpace : Type _ := RKHS.OfKernel η.kernel

/-!

## B. The displaced vacua

-/

/-- The vector that stands for the state `W(y) Ω`, the quasi-free state `Ω` displaced by the Weyl
operator of the phase-space vector `y`. -/
def displacedVacuum (y : V) : η.QuantumHilbertSpace := RKHS.kerFun η.QuantumHilbertSpace y 1

lemma inner_displacedVacuum (x y : V) :
    ⟪η.displacedVacuum x, η.displacedVacuum y⟫_ℂ = η.overlap x y := by
  rw [displacedVacuum, displacedVacuum, RKHS.kerFun_inner, RKHS.kerFun_apply,
    RKHS.OfKernel.kernel_ofKernel]
  simp [kernel_apply]

lemma denseRange_linearCombination_displacedVacuum :
    DenseRange (Finsupp.linearCombination ℂ η.displacedVacuum) := by
  have hspan : Submodule.span ℂ {RKHS.kerFun η.QuantumHilbertSpace y v | (y) (v)} ≤
      Submodule.span ℂ (Set.range η.displacedVacuum) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, v, rfl⟩
    have h : RKHS.kerFun η.QuantumHilbertSpace y v = v • η.displacedVacuum y := by
      rw [displacedVacuum, ← map_smul, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← RKHS.kerFun_dense η.QuantumHilbertSpace]
  exact Submodule.topologicalClosure_mono hspan

lemma ext_displacedVacuum {S T : η.QuantumHilbertSpace →L[ℂ] η.QuantumHilbertSpace}
    (h : ∀ y, S (η.displacedVacuum y) = T (η.displacedVacuum y)) : S = T := by
  refine ContinuousLinearMap.coeFn_injective
    (η.denseRange_linearCombination_displacedVacuum.equalizer S.continuous T.continuous ?_)
  funext c
  simp only [Function.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    h]

end QuasiFreeCovariance

end WeylSystem

end QuantumMechanics
