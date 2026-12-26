/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Hermitian
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.ElectricCharge
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Basic
/-!

# The gauge algebra acting on the Higgs doublet

## i. Overview

The Higgs doublet `Φ` is a color singlet and a weak isospin doublet. Its hypercharge is `1/2`.
A generator `a = (X, W, y)` of the gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` acts on it by the
hermitian matrix `T_a = W + y / 2`. This action is `HiggsVec.gaugeAlgebraRepresentation`. The
hypercharge is normalized as in `StandardModel.hypercharge`. The electric charge is then
`Q = T₃ + Y`. The action of the gauge group itself is Physlib's `HiggsVec.repGaugeGroupI`. There
hypercharges are normalized as `6Y`. The `U(1)` factor acts there by its third power. The group
action is the exponential of the action defined here. This is the lemma
`HiggsVec.repGaugeGroupI_exp_apply`.

The generators enter the Lagrangian density through the covariant derivative. In natural units
this is `D_μ Φ = ∂_μ Φ - i T_{A_μ} Φ`. Here the generator `A_μ` has weak isospin part
`g (W^1_μ σ1 + W^2_μ σ2 + W^3_μ σ3) / 2` and hypercharge part `g' B_μ`. The numbers `g` and `g'`
are the gauge couplings. The gauge fields are `W^1_μ, W^2_μ, W^3_μ` and `B_μ`. Lean labels the
Pauli matrices `σ1, σ2, σ3` from `0`, as `pauliBasis 0, pauliBasis 1, pauliBasis 2`. On the
constant vacuum `Φ₀ = (0, √(v² / 2))` the derivative `∂_μ Φ₀` vanishes. The kinetic term
`|D_μ Φ₀|²` is then built from the squared norms `‖T_a Φ₀‖²` computed here. The covariant
derivative itself is `HiggsField.covariantDerivative`. It is defined in another file.

For a generator `a` with weak isospin part `∑ i, (w i / 2) • pauliBasis i` and hypercharge part
`y`, this squared norm is `v² / 8 * (w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2)`. The generator `A_μ` above
has `w 0 = g W^1_μ`, `w 1 = g W^2_μ`, `w 2 = g W^3_μ` and `y = g' B_μ`. For these values the
squared norm is the mass term of the `W` and `Z` bosons. For `v ≠ 0`, the generators that
annihilate the vacuum are the sums of a color generator and a multiple of the electric charge.
These are the generators of the gluons and the photon. The gluons and the photon stay massless.

## ii. Key results

- `HiggsVec.gaugeAlgebraRepresentation` : the gauge algebra acting on the Higgs doublet.
- `HiggsVec.gaugeAlgebraRepresentation_sum_pauliBasis_apply` : the action written with the
  Pauli matrices.
- `HiggsVec.inner_gaugeAlgebraRepresentation` : each generator acts by a hermitian matrix.
- `HiggsVec.gaugeAlgebraRepresentation_lie` : the action obeys the commutation relations.
- `HiggsVec.gaugeAlgebraRepresentation_electricCharge_apply` : the electric charge acts on the
  Higgs doublet as `diag(1, 0)`.
- `HiggsVec.gaugeAlgebraRepresentation_ofReal_eq_zero_iff` : the generators that annihilate a
  nonzero vacuum are the sums of a color generator and a multiple of the electric charge.
- `HiggsVec.norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two` : the squared
  norm of the doublet to which a generator sends the vacuum `(0, √(v² / 2))`.
- `HiggsVec.repGaugeGroupI_exp_apply` : the group element `GaugeAlgebra.exp a` acts on the Higgs
  doublet by the exponential of `i` times the action of the generator `a`.
- `HiggsVec.repGaugeGroupI_exp_apply_of_gaugeAlgebraRepresentation_eq_zero` : a generator that
  annihilates a Higgs doublet generates gauge transformations that leave it unchanged.

## iii. Table of contents

- A. The action of the gauge algebra
- B. The action on the vacuum
- C. The squared norm on the vacuum
- D. The action of the gauge group

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.1 (the gauge boson mass matrix from the generators acting on the
  vacuum) and Section 20.2 (the covariant derivative of the Higgs doublet and the `W` and `Z`
  mass terms). [ref: peskin_schroeder_qft]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.E (the scalar
  doublet, whose vacuum leaves the photon massless, credited to Weinberg and Salam),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS5>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace HiggsVec

open SULieAlgebra InnerProductSpace Matrix PauliMatrix

/-!

## A. The action of the gauge algebra

-/

/-- The representation of the Standard Model gauge algebra on the Higgs doublet. The generator
  `a` acts by the hermitian matrix `W + y / 2`. Here `W = a.2.1.1` is its weak isospin part.
  The number `y = U1LieAlgebra.toReal a.2.2` is its hypercharge part. The factor `1/2` is the
  hypercharge of the Higgs doublet. The color part `a.1` does not act. -/
def gaugeAlgebraRepresentation : GaugeAlgebra →ₗ[ℝ] HiggsVec →ₗ[ℂ] HiggsVec where
  toFun a := toEuclideanLin (a.2.1.1 + (U1LieAlgebra.toReal a.2.2 / 2) • 1)
  map_add' a b := by
    rw [← map_add]
    congr 1
    simp only [Prod.snd_add, Prod.fst_add, Submodule.coe_add, map_add, add_div, add_smul]
    abel
  map_smul' r a := by
    ext φ i
    simp [smul_mulVec, mul_div_assoc, mul_assoc]

/-- The generator `a` acts on the Higgs doublet by the matrix `W + y / 2`. Here `W = a.2.1.1` is
  the weak isospin part of `a`. The number `y = U1LieAlgebra.toReal a.2.2` is its hypercharge
  part. -/
lemma gaugeAlgebraRepresentation_eq_toEuclideanLin (a : GaugeAlgebra) :
    gaugeAlgebraRepresentation a =
      toEuclideanLin (a.2.1.1 + (U1LieAlgebra.toReal a.2.2 / 2) • 1) := rfl

/-- The generator `a` sends the Higgs doublet `φ` to `W φ + (y / 2) φ`. Here `W = a.2.1.1` is
  the weak isospin part of `a`. The number `y = U1LieAlgebra.toReal a.2.2` is its hypercharge
  part. -/
lemma gaugeAlgebraRepresentation_apply (a : GaugeAlgebra) (φ : HiggsVec) :
    gaugeAlgebraRepresentation a φ =
      WithLp.toLp 2 (a.2.1.1 *ᵥ φ.ofLp) + (U1LieAlgebra.toReal a.2.2 / 2) • φ := by
  ext i
  simp [gaugeAlgebraRepresentation_eq_toEuclideanLin, smul_mulVec]

/-- A generator with weak isospin components `w i` and hypercharge component `y` acts on the
  Higgs doublet `φ` as `w i / 2` times the Pauli matrices `σ (Sum.inr i)` plus `y / 2` times
  the identity, where `1/2` is the hypercharge of the doublet. -/
lemma gaugeAlgebraRepresentation_sum_pauliBasis_apply (X : SULieAlgebra 3 ℂ) (w : Fin 3 → ℝ)
    (y : ℝ) (φ : HiggsVec) :
    gaugeAlgebraRepresentation
        (X, ∑ i, (w i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm y) φ =
      ∑ i, (w i / 2 : ℂ) • toEuclideanLin (σ (Sum.inr i)) φ + (y / 2 : ℂ) • φ := by
  rw [gaugeAlgebraRepresentation_apply]
  ext j
  simp [Fin.sum_univ_three, add_mulVec, smul_mulVec]

/-- The Higgs doublet is a color singlet. The color generator `X` acts on it by zero. -/
@[simp]
lemma gaugeAlgebraRepresentation_mk_zero_zero (X : SULieAlgebra 3 ℂ) :
    gaugeAlgebraRepresentation (X, 0, 0) = 0 := by
  simp [gaugeAlgebraRepresentation_eq_toEuclideanLin]

/-- The generator `a` acts on the Higgs doublet by a hermitian matrix. In the inner product of
  two Higgs doublets `φ` and `ψ`, its action can be moved from `φ` to `ψ`. -/
lemma inner_gaugeAlgebraRepresentation (a : GaugeAlgebra) (φ ψ : HiggsVec) :
    ⟪gaugeAlgebraRepresentation a φ, ψ⟫_ℂ = ⟪φ, gaugeAlgebraRepresentation a ψ⟫_ℂ := by
  rw [gaugeAlgebraRepresentation_eq_toEuclideanLin]
  refine (isSymmetric_toEuclideanLin_iff.mpr ?_) φ ψ
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, star_trivial,
    ← star_eq_conjTranspose, a.2.1.star_val_eq]

/-- The bracket `⁅a, b⁆` of two generators `a` and `b` acts on the Higgs doublet by
  `Complex.I • (T_a T_b - T_b T_a)`. Here `T_a` and `T_b` are the actions of `a` and `b` on the
  Higgs doublet. -/
lemma gaugeAlgebraRepresentation_lie (a b : GaugeAlgebra) :
    gaugeAlgebraRepresentation ⁅a, b⁆ = Complex.I •
      (gaugeAlgebraRepresentation a ∘ₗ gaugeAlgebraRepresentation b -
        gaugeAlgebraRepresentation b ∘ₗ gaugeAlgebraRepresentation a) := by
  have h (A B : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℝ) :
      (A + α • 1) * (B + β • 1) - (B + β • 1) * (A + α • 1) = A * B - B * A := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  simp only [gaugeAlgebraRepresentation_eq_toEuclideanLin]
  rw [← toLpLin_mul_same, ← toLpLin_mul_same, ← map_sub, ← map_smul, h,
    LieAlgebra.Prod.bracket_apply, LieAlgebra.Prod.bracket_apply,
    trivial_lie_zero U1LieAlgebra U1LieAlgebra, map_zero, zero_div, zero_smul, add_zero,
    val_bracket]

/-- The electric charge acts on the Higgs doublet `φ` as `diag(1, 0)`. The upper component `φ 0`
  has electric charge `1`. The lower component is neutral. -/
lemma gaugeAlgebraRepresentation_electricCharge_apply (φ : HiggsVec) :
    gaugeAlgebraRepresentation GaugeAlgebra.electricCharge φ = !₂[φ 0, 0] := by
  rw [gaugeAlgebraRepresentation_apply, GaugeAlgebra.val_electricCharge_snd_fst]
  ext i
  fin_cases i <;> simp [vecHead, vecTail] <;> ring

/-!

## B. The action on the vacuum

The vacuum is the Higgs doublet `ofReal r = (0, √r)`. The number `r` is its squared norm. For
the vacuum expectation value `v`, the squared norm is `r = v² / 2`. The generators that
annihilate a nonzero vacuum are unbroken. Their gauge bosons stay massless.

-/

/-- The generator `a` sends the vacuum `ofReal r = (0, √r)` to `(W₀₁ √r, (W₁₁ + y / 2) √r)`.
  Here `W₀₁ = a.2.1.1 0 1` and `W₁₁ = a.2.1.1 1 1` are entries of the weak isospin part of `a`.
  The number `y = U1LieAlgebra.toReal a.2.2` is its hypercharge part. -/
lemma gaugeAlgebraRepresentation_ofReal (a : GaugeAlgebra) (r : ℝ) :
    gaugeAlgebraRepresentation a (ofReal r) =
      !₂[a.2.1.1 0 1 * Real.sqrt r,
        (a.2.1.1 1 1 + (U1LieAlgebra.toReal a.2.2 : ℂ) / 2) * Real.sqrt r] := by
  rw [gaugeAlgebraRepresentation_apply]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The electric charge annihilates the vacuum `ofReal r = (0, √r)`. The vacuum is electrically
  neutral. -/
@[simp]
lemma gaugeAlgebraRepresentation_electricCharge_ofReal (r : ℝ) :
    gaugeAlgebraRepresentation GaugeAlgebra.electricCharge (ofReal r) = 0 := by
  rw [gaugeAlgebraRepresentation_electricCharge_apply]
  ext i
  fin_cases i <;> simp

/-- For `r > 0`, the generator `a` annihilates the vacuum `ofReal r = (0, √r)` exactly when it
  is the sum of a color generator and a multiple of the electric charge. -/
lemma gaugeAlgebraRepresentation_ofReal_eq_zero_iff (a : GaugeAlgebra) {r : ℝ} (hr : 0 < r) :
    gaugeAlgebraRepresentation a (ofReal r) = 0 ↔
      a = (a.1, 0, 0) + U1LieAlgebra.toReal a.2.2 • GaugeAlgebra.electricCharge := by
  constructor
  · intro h
    have hs : (Real.sqrt r : ℂ) ≠ 0 := by simp [Real.sqrt_ne_zero'.mpr hr]
    rw [gaugeAlgebraRepresentation_ofReal] at h
    have h01 : a.2.1.1 0 1 = 0 := by
      simpa [hs] using congrArg (fun φ : HiggsVec => φ.ofLp 0) h
    have h11 : a.2.1.1 1 1 + (U1LieAlgebra.toReal a.2.2 : ℂ) / 2 = 0 := by
      simpa [hs] using congrArg (fun φ : HiggsVec => φ.ofLp 1) h
    have h10 : a.2.1.1 1 0 = 0 := by
      simpa [h01] using (congrFun (congrFun a.2.1.star_val_eq 1) 0).symm
    have h00 : a.2.1.1 0 0 = (U1LieAlgebra.toReal a.2.2 : ℂ) / 2 := by
      linear_combination (trace_fin_two a.2.1.1).symm.trans a.2.1.trace_val_eq_zero - h11
    refine Prod.ext (by simp) (Prod.ext (Subtype.ext ?_) (U1LieAlgebra.toReal.injective (by simp)))
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliMatrix_inr_two, h00, h01, h10, eq_neg_of_add_eq_zero_left h11] <;> ring
  · intro h
    rw [h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      gaugeAlgebraRepresentation_mk_zero_zero, gaugeAlgebraRepresentation_electricCharge_ofReal,
      LinearMap.zero_apply, smul_zero, add_zero]

/-!

## C. The squared norm on the vacuum

A generator with weak isospin part `∑ i, (w i / 2) • pauliBasis i` and hypercharge part `y` is
the combination `w 0 T₁ + w 1 T₂ + w 2 T₃ + y Y`. Here `T₁, T₂, T₃` are the weak isospin
generators. The hypercharge generator is `Y`. The weak isospin generators are half the Pauli
matrices `σ1, σ2, σ3`. Lean labels these from `0`, as `pauliBasis 0, pauliBasis 1, pauliBasis 2`.
In the covariant derivative, `w 0 = g W^1_μ`, `w 1 = g W^2_μ`, `w 2 = g W^3_μ` and `y = g' B_μ`.

With these values, the generator sends the vacuum `(0, √r)` to a doublet with first entry
`g (W^1_μ - W^2_μ * Complex.I) / 2 * √r`. This entry is proportional to the charged `W` boson
field. The second entry is `(g' B_μ - g W^3_μ) / 2 * √r`. It is proportional to the `Z` boson
field. The squared norm of this doublet is the mass term of the `W` and `Z` bosons.

-/

/-- A generator with weak isospin part `∑ i, (w i / 2) • pauliBasis i` and hypercharge part `y`
  sends the vacuum `ofReal r = (0, √r)` to
  `((w 0 - w 1 * Complex.I) / 2 * √r, (y - w 2) / 2 * √r)`. -/
lemma gaugeAlgebraRepresentation_sum_pauliBasis_ofReal (X : SULieAlgebra 3 ℂ) (w : Fin 3 → ℝ)
    (y r : ℝ) :
    gaugeAlgebraRepresentation
        (X, ∑ i, (w i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm y) (ofReal r) =
      !₂[(w 0 - w 1 * Complex.I) / 2 * Real.sqrt r, (y - w 2) / 2 * Real.sqrt r] := by
  rw [gaugeAlgebraRepresentation_ofReal]
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_three, pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two] <;>
    ring_nf <;> simp

/-- For `r ≥ 0`, a generator with weak isospin part `∑ i, (w i / 2) • pauliBasis i` and
  hypercharge part `y` sends the vacuum `ofReal r = (0, √r)` to a doublet of squared norm
  `r / 4 * (w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2)`. -/
lemma norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal (X : SULieAlgebra 3 ℂ)
    (w : Fin 3 → ℝ) (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖gaugeAlgebraRepresentation
        (X, ∑ i, (w i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm y) (ofReal r)‖ ^ 2 =
      r / 4 * (w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2) := by
  rw [gaugeAlgebraRepresentation_sum_pauliBasis_ofReal, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  linear_combination ((w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2) / 4) * Real.sq_sqrt hr

/-- A generator with weak isospin part `∑ i, (w i / 2) • pauliBasis i` and hypercharge part `y`
  sends the vacuum `ofReal (v ^ 2 / 2)` to a doublet of squared norm
  `v ^ 2 / 8 * (w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2)`. Here `v` is the vacuum expectation value. -/
lemma norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two
    (X : SULieAlgebra 3 ℂ) (w : Fin 3 → ℝ) (y v : ℝ) :
    ‖gaugeAlgebraRepresentation
        (X, ∑ i, (w i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm y)
        (ofReal (v ^ 2 / 2))‖ ^ 2 =
      v ^ 2 / 8 * (w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2) := by
  rw [norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal X w y (by positivity)]
  ring

/-!

## D. The action of the gauge group

Physlib's `repGaugeGroupI` is the action of the gauge group on the Higgs doublet. The group
element `GaugeAlgebra.exp a` of a generator `a` acts by the exponential of `Complex.I • T_a`.
Here `T_a` is the action `gaugeAlgebraRepresentation a` of the generator. So the action of the
gauge algebra defined in this file is the generator form of Physlib's action of the gauge group.
The hypercharge `1/2` used here agrees with the third power of the `U(1)` factor used there.

-/

/-- The group element `GaugeAlgebra.exp a` of a generator `a` acts on the Higgs doublet by the
  matrix exponential of `Complex.I • (W + (y / 2) • 1)`. Here `W = a.2.1.1` is the weak isospin
  part of `a`. The number `y = U1LieAlgebra.toReal a.2.2` is its hypercharge part. -/
lemma repGaugeGroupI_exp_eq_toEuclideanLin (a : GaugeAlgebra) :
    (repGaugeGroupI (GaugeAlgebra.exp a) : HiggsVec →ₗ[ℂ] HiggsVec) = toEuclideanLin
      (NormedSpace.exp (Complex.I • (a.2.1.1 + (U1LieAlgebra.toReal a.2.2 / 2) • 1))) := by
  have hy : Complex.I • ((U1LieAlgebra.toReal a.2.2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Complex.I * (U1LieAlgebra.toReal a.2.2 / 2)) • 1 := by
    ext i j
    simp [mul_assoc]
  have hu : ((GaugeAlgebra.exp a).toU1 ^ 3 : unitary ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal (NormedSpace.exp fun _ => Complex.I * (U1LieAlgebra.toReal a.2.2 / 2)) := by
    rw [Submonoid.smul_def, smul_one_eq_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    simp only [GaugeAlgebra.toU1_exp, SubmonoidClass.coe_pow, U1LieAlgebra.coe_exp, map_smul,
      smul_eq_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  refine LinearMap.ext fun φ => ?_
  rw [repGaugeGroupI_apply_eq_U1_smul_SU2, smul_add, hy,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), smul_one_eq_diagonal,
    exp_diagonal, ← hu, mul_smul_comm, mul_one, GaugeAlgebra.toSU2_exp, SULieAlgebra.coe_exp]
  rfl

open scoped Matrix.Norms.Operator in
/-- The group element `GaugeAlgebra.exp a` of a generator `a` acts on the Higgs doublet `φ` by
  the exponential of `Complex.I • T_a`. Here `T_a` is the action `gaugeAlgebraRepresentation a`
  of the generator `a` on the Higgs doublet, taken as a continuous linear map. -/
lemma repGaugeGroupI_exp_apply (a : GaugeAlgebra) (φ : HiggsVec) :
    repGaugeGroupI (GaugeAlgebra.exp a) φ = NormedSpace.exp
      (Complex.I • LinearMap.toContinuousLinearMap (gaugeAlgebraRepresentation a)) φ := by
  have h := NormedSpace.map_exp (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toLinearMap.continuous_of_finiteDimensional
    (Complex.I • (a.2.1.1 + (U1LieAlgebra.toReal a.2.2 / 2) • 1))
  rw [map_smul] at h
  rw [repGaugeGroupI_exp_eq_toEuclideanLin, gaugeAlgebraRepresentation_eq_toEuclideanLin]
  exact DFunLike.congr_fun h φ

/-- A generator `a` that annihilates the Higgs doublet `φ` generates a gauge transformation
  `GaugeAlgebra.exp a` that leaves `φ` unchanged. So the generators that annihilate the vacuum
  generate unbroken gauge transformations. -/
lemma repGaugeGroupI_exp_apply_of_gaugeAlgebraRepresentation_eq_zero {a : GaugeAlgebra}
    {φ : HiggsVec} (h : gaugeAlgebraRepresentation a φ = 0) :
    repGaugeGroupI (GaugeAlgebra.exp a) φ = φ := by
  rw [repGaugeGroupI_exp_apply]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (Complex.I • LinearMap.toContinuousLinearMap (gaugeAlgebraRepresentation a))).map
    (ContinuousLinearMap.apply ℂ HiggsVec φ) (ContinuousLinearMap.apply ℂ HiggsVec φ).continuous
  refine hs.unique ((hasSum_ite_eq 0 φ).congr_fun fun n => ?_)
  rcases n with _ | n
  · simp
  · simp [pow_succ, h]

/-- The gauge transformation `exp (θ • electricCharge)` generated by the electric charge leaves
  the vacuum `ofReal r = (0, √r)` unchanged, for every real angle `θ`. So electromagnetism is
  unbroken. -/
lemma repGaugeGroupI_exp_smul_electricCharge_ofReal (θ r : ℝ) :
    repGaugeGroupI (GaugeAlgebra.exp (θ • GaugeAlgebra.electricCharge)) (ofReal r) = ofReal r := by
  rw [GaugeAlgebra.exp_smul_electricCharge, electromagnetismU1_repGaugeGroupI_ofReal]

end HiggsVec

end StandardModel
