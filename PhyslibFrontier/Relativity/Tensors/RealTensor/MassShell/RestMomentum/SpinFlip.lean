/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.SpinFlip
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinZeroEquiv
/-!

# The spin flip of a massive particle at rest

## i. Overview

Time reversal reverses every angular momentum, and in quantum mechanics it acts by an antiunitary
operator. Such an operator is antilinear and keeps the overlap of two states up to complex
conjugation. For a particle of nonzero mass `m` at rest, with `c` the speed of light, the spin
states of spin `j = n / 2` are the vectors of the Hilbert space `ℂⁿ⁺¹`. On them acts the spin
`n / 2` representation `Lorentz.Vector.spinRepresentation c m n` of the lifted little group.
Time reversal acts on these spin states by the spin flip `Lorentz.Vector.spinFlip n`. This module
only treats the spin states at rest. Time reversal is not in the restricted Poincaré group, and its
action on the one-particle space is not built here.

In the orthonormal basis of spin states, the state with index `k` has spin component `n / 2 - k`
along the z axis. The index `k.rev` is `n - k`. The spin flip sends the state with coordinates `v`
to the state whose coordinate with index `l` is `(-1) ^ l * star (v l.rev)`. This is the spin flip
of homogeneous polynomials, `Lorentz.SL2C.homogeneousPolynomialSpinFlip n`, written in these
coordinates. For `n = 1` it is the spin flip `metricRaw *ᵥ star ξ` of spin one-half. Here
`metricRaw` is Physlib's spinor metric `!![0, 1; -1, 0]`. For `n = 0` there is a single spin
state, and the spin flip is complex conjugation of its component. Through
`Lorentz.Vector.spinZeroEquiv` this is complex conjugation of a scalar.

The spin flip commutes with the rotations of the little group. It reverses every spin component.
Applying a spin matrix after the spin flip gives minus the spin flip of the spin matrix applied
first. Applied twice it multiplies every state by `(-1) ^ n`.

For half-integer spin, `n` odd, the square is `-1`. Then every state is orthogonal to its spin flip.
So no nonzero state is sent to a multiple of itself. This is Kramers' theorem. In a system
invariant under time reversal, every energy level of a particle of half-integer spin is at least
twofold degenerate.

## ii. Key results

- `Lorentz.Vector.spinFlip` : the spin flip, an antiunitary operator on the spin states.
- `Lorentz.Vector.spinRepresentation_spinFlip` : it commutes with the rotations of the little
  group.
- `Lorentz.Vector.spinFlip_toEuclideanCLM_spinMatrix_apply` : it reverses every spin component.
- `Lorentz.Vector.spinFlip_toEuclideanCLM_sum_smul_spinMatrix_apply` : it reverses the spin
  component along every real direction.
- `Lorentz.Vector.spinFlip_single` : it reverses the spin component along the z axis of the basis
  states.
- `Lorentz.Vector.spinFlip_spinFlip` : applied twice it multiplies every state by `(-1) ^ n`.
- `Lorentz.Vector.inner_spinFlip_spinFlip` : it keeps the overlap of two states up to complex
  conjugation.
- `Lorentz.Vector.inner_spinFlip_eq_zero` and `Lorentz.Vector.spinFlip_ne_smul_self` : Kramers'
  theorem for half-integer spin.
- `Lorentz.Vector.ofLp_spinFlip_one_eq_metricRaw_mulVec_star` : for spin one-half it is the spinor
  metric times the complex conjugate.
- `Lorentz.Vector.spinFlip_zero_spinZeroEquiv` : for spin zero it is complex conjugation of the
  single spin state.

## iii. Table of contents

- A. The spin flip
- B. Rotations and spin
- C. The square of the spin flip and Kramers' theorem
- D. Spin one-half
- E. Spin zero

## iv. References

* Wikipedia, Kramers' theorem, section Mathematical statement and proof, time reversal of spin
  states as an antiunitary operator that reverses the spin, with square `-1` for half-integer
  spin, and the orthogonality of a state and its time reverse.
  <https://en.wikipedia.org/wiki/Kramers%27_theorem#Mathematical_statement_and_proof>.
  [ref: wikipedia_kramers_theorem]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup Complex

variable {c : SpeedOfLight} {m : ℝ} {n : ℕ}

/-!

## A. The spin flip

-/

/-- The spin flip of the spin states of a particle of spin `n / 2`, the action of time reversal on
them. It sends the state with coordinates `v` in the orthonormal basis of spin states to the state
whose coordinate with index `l` is `(-1) ^ l * star (v l.rev)`, where `l.rev` is the index `n - l`.
It is antiunitary. -/
def spinFlip (n : ℕ) : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2 fun l => (-1 : ℂ) ^ (l : ℕ) * star (v l.rev)
  invFun v := WithLp.toLp 2 fun l => (-1 : ℂ) ^ (l.rev : ℕ) * star (v l.rev)
  map_add' v w := by
    ext l
    simp [mul_add]
  map_smul' a v := by
    ext l
    simp only [PiLp.smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
    ring
  left_inv v := by
    ext l
    simp [← mul_assoc, ← mul_pow]
  right_inv v := by
    ext l
    simp [← mul_assoc, ← mul_pow]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ fun l => by simp

lemma ofLp_spinFlip_apply (v : EuclideanSpace ℂ (Fin (n + 1))) (l : Fin (n + 1)) :
    (spinFlip n v).ofLp l = (-1 : ℂ) ^ (l : ℕ) * star (v.ofLp l.rev) := rfl

/-- The spin flip on `ℂⁿ⁺¹` is the spin flip of homogeneous polynomials written in the coordinates
of the orthonormal basis of spin states. -/
lemma spinFlip_toLp_equivFun (f : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n) :
    spinFlip n (WithLp.toLp 2 ((spinStateBasis n).equivFun f)) =
      WithLp.toLp 2 ((spinStateBasis n).equivFun (homogeneousPolynomialSpinFlip n f)) := by
  ext l
  rw [ofLp_spinFlip_apply, PiLp.toLp_apply, PiLp.toLp_apply, Module.Basis.equivFun_apply,
    Module.Basis.equivFun_apply, spinStateBasis_repr_homogeneousPolynomialSpinFlip]

/-- The spin flip keeps the overlap of two spin states up to complex conjugation. -/
lemma inner_spinFlip_spinFlip (v w : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ (spinFlip n v) (spinFlip n w) = inner ℂ w v := by
  simp only [PiLp.inner_apply, ofLp_spinFlip_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
  simp only [RCLike.inner_apply, Fin.revPerm_apply, map_mul, map_pow, map_neg, map_one]
  have h1 : ((-1 : ℂ) ^ (l : ℕ)) * (-1) ^ (l : ℕ) = 1 := by rw [← mul_pow]; norm_num
  simp only [Complex.star_def, Complex.conj_conj]
  linear_combination (v.ofLp l.rev * (starRingEnd ℂ) (w.ofLp l.rev)) * h1

/-!

## B. Rotations and spin

-/

/-- For a particle of nonzero mass at rest, the spin flip commutes with every rotation of the
little group. -/
lemma spinRepresentation_spinFlip (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n A (spinFlip n v) = spinFlip n (spinRepresentation c m n A v) := by
  obtain ⟨f, rfl⟩ : ∃ f, WithLp.toLp 2 ((spinStateBasis n).equivFun f) = v :=
    ⟨(spinStateBasis n).equivFun.symm v.ofLp, by
      rw [LinearEquiv.apply_symm_apply, WithLp.toLp_ofLp]⟩
  rw [spinFlip_toLp_equivFun, spinRepresentation_toLp_equivFun, spinRepresentation_toLp_equivFun,
    spinFlip_toLp_equivFun, homogeneousPolynomialSpinFlip_homogeneousPolynomialRepresentation n
      ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2)]

/-- The spin flip reverses the spin component along every coordinate axis. -/
lemma spinFlip_toEuclideanCLM_spinMatrix_apply (i : Fin 3) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinFlip n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (lorentzAlgebra.spinMatrix n i) v) =
      -Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i)
        (spinFlip n v) := by
  ext l
  rw [ofLp_spinFlip_apply, PiLp.neg_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, star_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have h := lorentzAlgebra.spinMatrix_apply_rev_rev n i l k.rev
  have h1 : ((-1 : ℂ) ^ (l : ℕ)) * (-1) ^ (l : ℕ) = 1 := by rw [← mul_pow]; norm_num
  rw [Fin.rev_rev] at h
  simp only [Fin.revPerm_apply, ofLp_spinFlip_apply, Fin.rev_rev, h, star_mul,
    star_neg, star_pow, star_one, star_star, pow_add]
  linear_combination (-(lorentzAlgebra.spinMatrix n i l k.rev * (-1) ^ (k.rev : ℕ) *
    star (v.ofLp k))) * h1

/-- The spin flip reverses the spin component along every real direction. -/
lemma spinFlip_toEuclideanCLM_sum_smul_spinMatrix_apply (u : Fin 3 → ℝ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinFlip n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ i, (u i : ℂ) • lorentzAlgebra.spinMatrix n i) v) =
      -Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ i, (u i : ℂ) • lorentzAlgebra.spinMatrix n i) (spinFlip n v) := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, spinFlip_toEuclideanCLM_spinMatrix_apply,
    _root_.smul_neg, Finset.sum_neg_distrib]

/-- The spin flip sends each basis state to the basis state with the opposite spin component along
the z axis, up to a sign. -/
lemma spinFlip_single (k : Fin (n + 1)) :
    spinFlip n (EuclideanSpace.single k 1) =
      (-1 : ℂ) ^ (k.rev : ℕ) • EuclideanSpace.single k.rev 1 := by
  ext l
  rw [ofLp_spinFlip_apply]
  by_cases h : l = k.rev
  · subst h
    simp
  · simp [h, show l.rev ≠ k from fun h' => h (by rw [← h', Fin.rev_rev])]

/-!

## C. The square of the spin flip and Kramers' theorem

-/

/-- Applying the spin flip twice multiplies every spin state of spin `n / 2` by `(-1) ^ n`. -/
lemma spinFlip_spinFlip (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinFlip n (spinFlip n v) = (-1 : ℂ) ^ n • v := by
  obtain ⟨f, rfl⟩ : ∃ f, WithLp.toLp 2 ((spinStateBasis n).equivFun f) = v :=
    ⟨(spinStateBasis n).equivFun.symm v.ofLp, by
      rw [LinearEquiv.apply_symm_apply, WithLp.toLp_ofLp]⟩
  rw [spinFlip_toLp_equivFun, spinFlip_toLp_equivFun,
    homogeneousPolynomialSpinFlip_homogeneousPolynomialSpinFlip, map_smul, WithLp.toLp_smul]

/-- For half-integer spin every spin state is orthogonal to its spin flip. -/
lemma inner_spinFlip_eq_zero (hn : Odd n) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ v (spinFlip n v) = 0 := by
  have h := inner_spinFlip_spinFlip (spinFlip n v) v
  rw [spinFlip_spinFlip, hn.neg_one_pow, neg_one_smul, inner_neg_left] at h
  linear_combination -h / 2

/-- For half-integer spin the spin flip sends no nonzero spin state to a multiple of itself. -/
lemma spinFlip_ne_smul_self (hn : Odd n) {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0)
    (a : ℂ) : spinFlip n v ≠ a • v := by
  intro h
  have h0 := inner_spinFlip_eq_zero hn v
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_eq_zero] at h0
  rcases h0 with ha | h0
  · rw [ha, zero_smul, LinearIsometryEquiv.map_eq_zero_iff] at h
    exact hv h
  · exact hv (by simpa using h0)

/-!

## D. Spin one-half

-/

open Matrix in
/-- For spin one-half the spin flip of a spin state is Physlib's spinor metric `metricRaw` times
its complex conjugate. -/
lemma ofLp_spinFlip_one_eq_metricRaw_mulVec_star (v : EuclideanSpace ℂ (Fin 2)) :
    (spinFlip 1 v).ofLp = Fermion.metricRaw *ᵥ star v.ofLp := by
  ext l
  rw [Fermion.metricRaw_mulVec]
  fin_cases l <;> simp [ofLp_spinFlip_apply]

/-!

## E. Spin zero

-/

/-- For spin zero the spin flip of the single spin state given by a complex number is the spin
state given by its complex conjugate. -/
lemma spinFlip_zero_spinZeroEquiv (a : ℂ) :
    spinFlip 0 (spinZeroEquiv c m a) = spinZeroEquiv c m (star a) := by
  ext l
  rw [ofLp_spinFlip_apply, Fin.fin_one_eq_zero l]
  simp [spinZeroEquiv_apply]

end Vector

end Lorentz
