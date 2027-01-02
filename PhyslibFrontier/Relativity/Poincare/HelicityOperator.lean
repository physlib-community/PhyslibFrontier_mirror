/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.PauliLubanskiOperator.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
/-!

# The helicity operator of a massive particle

## i. Overview

The helicity of a particle is its spin component along its direction of motion. Take a particle of
spin `j = n / 2` with four-momentum `k`. Its direction of motion is the unit vector along the
spatial momentum `k.spatialPart`, with components `k (Sum.inr i) / ‖k.spatialPart‖`. The spin
component along it is the matrix
`∑ i, (k (Sum.inr i) / ‖k.spatialPart‖) • lorentzAlgebra.spinMatrix n i`, in units of the reduced
Planck constant `ℏ`. The helicity operator `Lorentz.ISL2C.helicityOperator μ n` applies this matrix
to the spin state at every four-momentum `k`. It acts on the one-particle Hilbert space of
square-integrable wave functions on a momentum orbit, for a measure `μ` on the orbit. At a
four-momentum with zero spatial part the direction of motion is not defined. There Lean divides by
zero to zero, so the helicity operator gives zero.

The helicity operator is bounded and self-adjoint, so helicity is an observable. It is a
combination of the spin operators `Lorentz.ISL2C.spinOperator`, with the components of the
direction of motion as coefficients. It commutes with the four-momentum. For spin one-half its
square is `1 / 4` on states with nonzero spatial momentum.

On the massive positive-energy mass shell, with the standard boosts
`Lorentz.ISL2C.standardBoost`, the time component of the Pauli–Lubanski operator is the length of
the spatial momentum times the helicity operator. The states then transform by
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`. Translations and rotations commute with the
helicity operator, so the helicity of a massive particle does not change under them.

The helicity of a particle of spin `n / 2` with nonzero spatial momentum takes only the values
`n / 2 - l`, for `l = 0, 1, …, n`, as the spin component along a fixed axis does. The helicity
operator solves the characteristic equation of the spin component along the z axis on these
states. States of different helicities are orthogonal. A polynomial in the helicity operator
applies the same polynomial in the spin component along the direction of motion at every
four-momentum. On a state of definite helicity it multiplies by the value of the polynomial at
that helicity. It commutes with every linear map that commutes with the helicity operator. The
projections onto the helicities are such polynomials, in `Lorentz.ISL2C.helicityProjection`. For
the invariant measure on a massive orbit, zero spatial momentum is a null set, so the helicity
operator solves the characteristic equation on every state. Together with the projections, this
shows that its spectrum is exactly the set of the helicities `n / 2 - l`. This is
`Lorentz.ISL2C.spectrum_helicityOperator_massiveOrbitMeasure`.

## ii. Key results

- `Lorentz.ISL2C.helicityOperator` : the helicity operator of a particle of spin `n / 2`.
- `Lorentz.ISL2C.coeFn_helicityOperator` : it applies the spin component along the direction of
  motion at every four-momentum.
- `Lorentz.ISL2C.coeFn_helicityOperator_eq_sum_spinOperator` : it is a combination of the spin
  operators.
- `Lorentz.ISL2C.isSelfAdjoint_helicityOperator` : it is self-adjoint.
- `Lorentz.ISL2C.helicityOperator_one_helicityOperator_one` : for spin one-half its square is
  `1 / 4` on states with nonzero spatial momentum.
- `Lorentz.ISL2C.fourMomentumOperator_helicityOperator` : it commutes with the four-momentum.
- `Lorentz.ISL2C.coeFn_pauliLubanskiOperator_standardBoost_inl` : the time component of the
  Pauli–Lubanski operator is the length of the spatial momentum times the helicity operator.
- `Lorentz.ISL2C.inducedUnitaryRepresentation_ofTranslation_helicityOperator` : it commutes with
  translations.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofSL2C_helicityOperator` : it commutes with
  rotations.
- `Lorentz.ISL2C.exists_eq_of_helicityOperator_eq_smul` : the helicity of a state with nonzero
  spatial momentum is one of the values `n / 2 - l`, for `l = 0, 1, …, n`.
- `Lorentz.ISL2C.inner_eq_zero_of_helicityOperator_eq_smul` : states of different helicities are
  orthogonal.
- `Lorentz.ISL2C.aeval_helicityOperator_massiveOrbitMeasure_prod_eq_zero` : on a massive orbit,
  the helicity operator solves the characteristic equation of the spin component along the z axis.

## iii. Table of contents

- A. The helicity operator
- B. Helicity as an observable
- C. Helicity and four-momentum
- D. Poincaré transformations of the helicity
- E. The possible helicities

## iv. References

* Wikipedia, Helicity (particle physics), section Overview, helicity as the projection of the spin
  onto the direction of the momentum, and its invariance under rotations.
  <https://en.wikipedia.org/wiki/Helicity_(particle_physics)#Overview>.
  [ref: wikipedia_helicity_particle_physics]
* Wikipedia, Pauli–Lubanski pseudovector, section Definition, its time component as the angular
  momentum along the spatial momentum.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 5.1, equation (111), the
  canonical spin, whose Wigner rotation of a rotation is the rotation itself.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E111>. [ref: polyzou2012_spin]
-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable {q : Vector 3} (μ : Measure (MulAction.orbit (restricted 3) q)) (n : ℕ)

/-!

## A. The helicity operator

-/

/-- The spin component along the direction of motion of a four-momentum `p` changes the length of
a spin state at most by the sum of the norms of the three spin matrices. -/
lemma norm_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply_le (p : Vector 3)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ i, ((p (Sum.inr i) / ‖p.spatialPart‖ : ℝ) : ℂ) • lorentzAlgebra.spinMatrix n i) v‖ ≤
      (∑ i, ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (lorentzAlgebra.spinMatrix n i)‖) * ‖v‖ := by
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    ((Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (lorentzAlgebra.spinMatrix n i)).le_opNorm v)
  exact div_le_one_of_le₀ (PiLp.norm_apply_le p.spatialPart i) (norm_nonneg _)

lemma aestronglyMeasurable_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ : ℝ) : ℂ) •
          lorentzAlgebra.spinMatrix n i) (f k)) μ := by
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have hs : Continuous fun k : MulAction.orbit (restricted 3) q => (k : Vector 3).spatialPart :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => (Vector.coordCLM _).continuous.comp continuous_subtypeVal)
  have hc : AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q =>
      (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp
      ((((Vector.coordCLM _).continuous.comp continuous_subtypeVal).measurable).div
        (continuous_norm.comp hs).measurable)).aestronglyMeasurable
  exact hc.smul ((ContinuousLinearMap.continuous _).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f))

lemma memLp_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    MemLp (fun k : MulAction.orbit (restricted 3) q =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ : ℝ) : ℂ) •
          lorentzAlgebra.spinMatrix n i) (f k)) 2 μ :=
  (Lp.memLp f).of_le_mul
    (aestronglyMeasurable_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply μ n f)
    (ae_of_all _ fun _ => norm_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply_le n _ _)

/-- The helicity operator of a particle of spin `n / 2`. It applies the spin component along the
direction of motion to the spin state at every four-momentum of the orbit. The states are the
square-integrable wave functions on the orbit of the reference momentum `q`, for the measure `μ`. -/
def helicityOperator :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply μ n f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with k hk
        rw [hk, Pi.add_apply, Pi.add_apply, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a f] with k hk
        rw [hk, Pi.smul_apply, Pi.smul_apply, map_smul] }
    (∑ i, ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i)‖)
    (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply μ n f).coeFn_toLp]
        with k hk
      rw [LinearMap.coe_mk, AddHom.coe_mk, hk]
      exact norm_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply_le n _ _)

/-- At almost every four-momentum `k`, the helicity operator applies the spin component along the
direction of motion of `k` to the spin state of the wave function at `k`. -/
lemma coeFn_helicityOperator (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    helicityOperator μ n f =ᵐ[μ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ : ℝ) : ℂ) •
          lorentzAlgebra.spinMatrix n i) (f k) :=
  (memLp_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply μ n f).coeFn_toLp

/-- The helicity operator is the combination of the spin operators along the coordinate axes, with
the components of the direction of motion as coefficients. -/
lemma coeFn_helicityOperator_eq_sum_spinOperator (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    helicityOperator μ n f =ᵐ[μ] fun k =>
      ∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ : ℝ) : ℂ) •
        spinOperator μ n i f k := by
  filter_upwards [coeFn_helicityOperator μ n f,
    ae_all_iff.2 fun i => coeFn_spinOperator μ n i f] with k hk hS
  rw [hk]
  simp only [hS, map_sum, map_smul, sum_apply, smul_apply]

/-!

## B. Helicity as an observable

-/

/-- The helicity operator is symmetric. -/
lemma inner_helicityOperator_left (f g : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    inner ℂ (helicityOperator μ n f) g = inner ℂ f (helicityOperator μ n g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_helicityOperator μ n f, coeFn_helicityOperator μ n g] with k hf hg
  rw [hf, hg]
  have h : IsSelfAdjoint (∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ : ℝ) :
      ℂ) • lorentzAlgebra.spinMatrix n i) :=
    isSelfAdjoint_sum _ fun i _ => by
      rw [Complex.coe_smul]
      exact (IsSelfAdjoint.all _).smul (lorentzAlgebra.isHermitian_spinMatrix n i).isSelfAdjoint
  exact (h.map (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))).isSymmetric (f k) (g k)

/-- The helicity operator is self-adjoint, so helicity is an observable. -/
lemma isSelfAdjoint_helicityOperator : IsSelfAdjoint (helicityOperator μ n) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (inner_helicityOperator_left μ n)

/-- For a particle of spin one-half, the square of the helicity operator is `1 / 4` on states with
nonzero spatial momentum. -/
lemma helicityOperator_one_helicityOperator_one (f : Lp (EuclideanSpace ℂ (Fin (1 + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityOperator μ 1 (helicityOperator μ 1 f) = (1 / 4 : ℂ) • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_helicityOperator μ 1 (helicityOperator μ 1 f),
    coeFn_helicityOperator μ 1 f, Lp.coeFn_smul (1 / 4 : ℂ) f, hf] with k h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, ← mul_apply_eq_comp, ← map_mul,
    lorentzAlgebra.sum_smul_spinMatrix_one_mul_self]
  by_cases hk : (k : Vector 3).spatialPart = 0
  · rw [h4 hk, map_zero, _root_.smul_zero]
  · rw [sum_apply_inr_div_norm_spatialPart_sq _ hk, Complex.ofReal_one, map_smul, map_one,
      smul_apply, one_apply_eq_self]

/-!

## C. Helicity and four-momentum

-/

/-- The helicity operator keeps the domain of the four-momentum operator along the four-vector
`a`. -/
lemma helicityOperator_mem_domain_fourMomentumOperator (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ} (hf : f ∈ (fourMomentumOperator μ a).domain) :
    helicityOperator μ n f ∈ (fourMomentumOperator μ a).domain := by
  refine (memLp_toEuclideanCLM_sum_div_norm_smul_spinMatrix_apply μ n
    (((mem_domain_fourMomentumOperator_iff μ a f).1 hf).toLp _)).ae_eq ?_
  filter_upwards [coeFn_helicityOperator μ n f,
    ((mem_domain_fourMomentumOperator_iff μ a f).1 hf).coeFn_toLp] with k hk hP
  rw [hk, hP, map_smul]

/-- The helicity commutes with the four-momentum. -/
lemma fourMomentumOperator_helicityOperator (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin (n + 1))) μ a).domain) :
    fourMomentumOperator μ a ⟨_, helicityOperator_mem_domain_fourMomentumOperator μ n a f.2⟩ =
      helicityOperator μ n (fourMomentumOperator μ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ a
      ⟨_, helicityOperator_mem_domain_fourMomentumOperator μ n a f.2⟩,
    coeFn_helicityOperator μ n (fourMomentumOperator μ a f), coeFn_helicityOperator μ n f,
    coeFn_fourMomentumOperator μ a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- For the standard boosts, the time component of the Pauli–Lubanski operator of a massive
particle is the length of its spatial momentum times its helicity operator. -/
lemma coeFn_pauliLubanskiOperator_standardBoost_inl {c : SpeedOfLight} {m : ℝ} (hm : 0 < m)
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    (f : (pauliLubanskiOperator ρ (standardBoost c hm) n (Sum.inl 0)).domain) :
    pauliLubanskiOperator ρ (standardBoost c hm) n (Sum.inl 0) f =ᵐ[ρ] fun k =>
      (‖(k : Vector 3).spatialPart‖ : ℂ) •
        helicityOperator ρ n (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k := by
  filter_upwards [coeFn_pauliLubanskiOperator ρ (standardBoost c hm) n (Sum.inl 0) f,
    coeFn_helicityOperator ρ n (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)] with k hk hH
  have hk' : (k : Vector 3) ∈ massShell c m :=
    (Set.ext_iff.1 (massShell_eq_orbit_restMomentum hm) _).2 k.2
  rw [hk, hH, pauliLubanskiMatrix_standardBoost_inl n hm hk', ← smul_apply,
    ← map_smul, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul]
  by_cases h : ‖(k : Vector 3).spatialPart‖ = 0
  · have hi : (k : Vector 3) (Sum.inr i) = 0 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) (norm_eq_zero.1 h)
    rw [hi, zero_div, mul_zero]
  · rw [mul_div_cancel₀ _ h]

/-!

## D. Poincaré transformations of the helicity

-/

/-- Translations commute with the helicity operator, for any choice of standard Lorentz
transformations and any unitary spin representation of the little group. -/
lemma inducedUnitaryRepresentation_ofTranslation_helicityOperator (ℏ : ℝ)
    (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
      (EuclideanSpace ℂ (Fin (n + 1))))
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin (n + 1)) => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ] (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) (helicityOperator μ n f) =
      helicityOperator μ n
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL D hD hD' μ a
      (helicityOperator μ n f),
    coeFn_helicityOperator μ n f,
    coeFn_helicityOperator μ n (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f),
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL D hD hD' μ a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

section MassiveOrbit

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- Lifted rotations in the little group `SU(2)` of the rest momentum commute with the helicity
operator of a massive particle of spin `n / 2`. -/
lemma inducedUnitaryRepresentationSpin_ofSL2C_helicityOperator {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) (helicityOperator μₘ n f) =
      helicityOperator μₘ n (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem ℏ c hm n hR
      (helicityOperator μₘ n f),
    (measurePreserving_smul (toRestrictedLorentzGroup R⁻¹) μₘ).quasiMeasurePreserving.ae
      (coeFn_helicityOperator μₘ n f),
    coeFn_helicityOperator μₘ n (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f),
    coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem ℏ c hm n hR f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, spinRepresentation_toEuclideanCLM_sum_smul_spinMatrix_apply hm.ne']
  refine congrArg (fun M => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M
    (spinRepresentation c m n ⟨R, hR⟩ (f (toRestrictedLorentzGroup R⁻¹ • k))))
    (Finset.sum_congr rfl fun j _ => ?_)
  have hrot := LorentzGroup.rotation_smul_apply_inr_div_norm_spatialPart
    (littleGroupToRotations c hm.ne' ⟨R, hR⟩)
    ((toRestrictedLorentzGroup R⁻¹ • k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3)) : Vector 3) j
  rw [coe_littleGroupToRotations, toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul] at hrot
  rw [hrot]

end MassiveOrbit

/-!

## E. The possible helicities

-/

lemma coeFn_aeval_helicityOperator (p : Polynomial ℂ)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    Polynomial.aeval (helicityOperator μ n) p f =ᵐ[μ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (Polynomial.aeval (∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ :
          ℝ) : ℂ) • lorentzAlgebra.spinMatrix n i) p) (f k) := by
  induction p using Polynomial.induction_on generalizing f with
  | C a =>
    filter_upwards [Lp.coeFn_smul a f] with k hk
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, hk, Pi.smul_apply, map_smul, map_one]
  | add p q hp hq =>
    filter_upwards [Lp.coeFn_add (Polynomial.aeval (helicityOperator μ n) p f)
      (Polynomial.aeval (helicityOperator μ n) q f), hp f, hq f] with k hk hpk hqk
    rw [map_add, add_apply, hk, Pi.add_apply, hpk, hqk, map_add, map_add, add_apply]
  | monomial m a h =>
    filter_upwards [h (helicityOperator μ n f), coeFn_helicityOperator μ n f] with k hk hH
    rw [pow_succ, ← mul_assoc,
      map_mul (Polynomial.aeval _) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      Polynomial.aeval_X, mul_apply_eq_comp, hk, hH,
      map_mul (Polynomial.aeval _) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      Polynomial.aeval_X, map_mul (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)),
      mul_apply_eq_comp]

/-- A polynomial in the helicity operator multiplies a state of definite helicity by the value of
the polynomial at that helicity. -/
lemma aeval_helicityOperator_apply_of_helicityOperator_eq_smul (p : Polynomial ℂ)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ} {a : ℂ} (ha : helicityOperator μ n f = a • f) :
    Polynomial.aeval (helicityOperator μ n) p f = p.eval a • f := by
  let φ : (Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
      →ₐ[ℂ] Module.End ℂ (Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :=
    { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }
  have h := Polynomial.aeval_algHom_apply φ (helicityOperator μ n) p
  exact (congrArg (fun T : Module.End ℂ _ => T f) h).symm.trans
    (Module.End.aeval_apply_of_mem_apply_eq_smul ha)

/-- Every linear map of states that commutes with the helicity operator commutes with every
polynomial in it. -/
lemma aeval_helicityOperator_apply_of_forall_helicityOperator_apply (p : Polynomial ℂ)
    {ν : Measure (MulAction.orbit (restricted 3) q)}
    (T : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →ₗ[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ν)
    (hT : ∀ f, T (helicityOperator μ n f) = helicityOperator ν n (T f))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    T (Polynomial.aeval (helicityOperator μ n) p f) =
      Polynomial.aeval (helicityOperator ν n) p (T f) := by
  induction p using Polynomial.induction_on generalizing f with
  | C b =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      map_smul]
  | add p q hp hq => rw [map_add, add_apply, map_add, hp, hq, map_add, add_apply]
  | monomial m b h =>
    rw [pow_succ, ← mul_assoc,
      map_mul (Polynomial.aeval _) (Polynomial.C b * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval _) (Polynomial.C b * Polynomial.X ^ m) Polynomial.X,
      Polynomial.aeval_X, Polynomial.aeval_X, mul_apply_eq_comp, mul_apply_eq_comp, h, hT]

/-- On states with nonzero spatial momentum, the helicity operator of a particle of spin `n / 2`
solves the characteristic equation of the spin component along the z axis. -/
lemma aeval_helicityOperator_prod_apply_eq_zero (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    Polynomial.aeval (helicityOperator μ n)
      (∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k))) f = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_aeval_helicityOperator μ n _ f, hf,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin (n + 1))) 2 μ] with k hk hfk h0
  rw [hk, h0, Pi.zero_apply]
  by_cases hs : (k : Vector 3).spatialPart = 0
  · rw [hfk hs, map_zero]
  · rw [lorentzAlgebra.aeval_sum_smul_spinMatrix_prod_eq_zero n
      (sum_apply_inr_div_norm_spatialPart_sq _ hs), map_zero]
    rfl

/-- Every helicity of a state of a particle of spin `n / 2` with nonzero spatial momentum is one of
the values `n / 2 - l`, for `l = 0, 1, …, n`. -/
lemma exists_eq_of_helicityOperator_eq_smul {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf0 : f ≠ 0)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0)
    {a : ℂ} (ha : helicityOperator μ n f = a • f) :
    ∃ l : Fin (n + 1), a = n / 2 - l := by
  have hdiv := Polynomial.modByMonic_add_div
    (∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k)))
    (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, mul_comm] at hdiv
  have h := congrArg (fun p => Polynomial.aeval (helicityOperator μ n) p f) hdiv
  beta_reduce at h
  rw [aeval_helicityOperator_prod_apply_eq_zero μ n f hf] at h
  simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, add_apply,
    mul_apply_eq_comp, sub_apply, ha, Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self, sub_self, map_zero, add_zero] at h
  obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1
    (((smul_eq_zero.1 h).resolve_right hf0).symm.trans (Polynomial.eval_prod _ _ _)).symm
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hl
  exact ⟨l, hl⟩

/-- States of a particle of spin `n / 2` with different helicities are orthogonal. -/
lemma inner_eq_zero_of_helicityOperator_eq_smul {l l' : Fin (n + 1)} (hl : l ≠ l')
    {f g : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : helicityOperator μ n f = ((n / 2 : ℂ) - l) • f)
    (hg : helicityOperator μ n g = ((n / 2 : ℂ) - l') • g) : inner ℂ f g = 0 := by
  have h := inner_helicityOperator_left μ n f g
  rw [hf, hg, inner_smul_left, inner_smul_right] at h
  have hc : (starRingEnd ℂ) ((n / 2 : ℂ) - l) = (n / 2 : ℂ) - l := by
    simp [map_sub, map_div₀, map_ofNat]
  rw [hc] at h
  have hne : (n / 2 : ℂ) - l - ((n / 2 : ℂ) - l') ≠ 0 :=
    sub_ne_zero.2 fun h' => hl ((lorentzAlgebra.diag_spinMatrix_two n ▸
      lorentzAlgebra.injective_diag_spinMatrix_two n) h')
  exact (mul_eq_zero.1 (by rw [sub_mul, h, sub_self] :
    ((n / 2 : ℂ) - l - ((n / 2 : ℂ) - l')) * inner ℂ f g = 0)).resolve_left hne

section MassiveOrbitMeasure

variable (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

/-- For the invariant measure on a massive orbit, the helicity operator of a particle of spin
`n / 2` solves the characteristic equation of the spin component along the z axis. -/
lemma aeval_helicityOperator_massiveOrbitMeasure_prod_eq_zero :
    Polynomial.aeval (helicityOperator (massiveOrbitMeasure hm ht) n)
      (∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k))) = 0 :=
  ContinuousLinearMap.ext fun f => aeval_helicityOperator_prod_apply_eq_zero _ n f
    (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht f)

end MassiveOrbitMeasure

end Lorentz.ISL2C
