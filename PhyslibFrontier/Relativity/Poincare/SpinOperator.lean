/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.LpSpace.Basic
public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Basic
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpin
/-!

# The spin operators of a massive particle

## i. Overview

A massive particle of spin `j = n / 2` has a wave function with values in the `n + 1` spin states
`ℂⁿ⁺¹`, which is `EuclideanSpace ℂ (Fin (n + 1))`. The spin matrix
`lorentzAlgebra.spinMatrix n i` gives the spin component along the coordinate axis `i`, in units of
the reduced Planck constant `ℏ`. The spin operator `Lorentz.ISL2C.spinOperator μ n i` applies
this matrix to the spin state at every four-momentum. It acts on the one-particle Hilbert space of
square-integrable wave functions on a momentum orbit, for a measure `μ` on the orbit. It is a
bounded operator.

The spin operators are observables. They obey the angular momentum commutation relations, and
the square of the total spin is `j (j + 1)`. A wave function whose spin state at every momentum is
the basis state with index `l` has the spin component `n / 2 - l` along the z axis. The spin
commutes with the four-momentum, since the four-momentum multiplies the wave function by a number.

On the massive positive-energy mass shell the states transform by
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`, with the standard boosts
`Lorentz.ISL2C.standardBoost`. With this choice the spin is the canonical spin, the spin in the
rest frame reached by the boost without rotation. Translations commute with the spin operators.
For a rotation the Wigner element is the rotation itself, so the spin operators transform as a
vector under rotations. A rotation by the angle `θ` about a coordinate axis acts in two steps.
First it moves the four-momenta without turning the spin. This is the action of the induced
representation with the trivial action on the spin states, the orbital part. Then it turns the
spin state by `exp(-(θ * I) • S)`, with `S` the spin operator along that axis and `I` the imaginary
unit. So the spin operator is the spin part of the generator of the rotations.

## ii. Key results

- `Lorentz.ISL2C.spinOperator` : the spin operator along a coordinate axis.
- `Lorentz.ISL2C.coeFn_spinOperator` : it applies the spin matrix at every four-momentum.
- `Lorentz.ISL2C.isSelfAdjoint_spinOperator` : it is self-adjoint.
- `Lorentz.ISL2C.spinOperator_spinOperator_sub_spinOperator_spinOperator` : the angular momentum
  commutation relations.
- `Lorentz.ISL2C.sum_spinOperator_spinOperator` : the square of the total spin is `j (j + 1)`.
- `Lorentz.ISL2C.spinOperator_two_of_ae_apply_eq_zero` : states of definite spin component along
  the z axis.
- `Lorentz.ISL2C.fourMomentumOperator_spinOperator` : the spin commutes with the four-momentum.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofTranslation_spinOperator` : the spin commutes
  with translations.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofSL2C_spinOperator` : the spin operators
  transform as a vector under rotations.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis` : a rotation is the
  exponential of the spin operator after the orbital part.

## iii. Table of contents

- A. The spin operators
- B. The spin algebra
- C. Spin and four-momentum
- D. Poincaré transformations of the spin

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (73), the
  commutation relations of the spin operators and their commuting with the four-momentum.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E73>. [ref: polyzou2012_spin]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 5.1, equation (111), the
  canonical spin, whose Wigner rotation of a rotation is the rotation itself.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E111>. [ref: polyzou2012_spin]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.5, the massive one-particle states
  and the Wigner rotation. [ref: weinberg1995_qft1]
* Wikipedia, Angular momentum operator, section Commutation relations.
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Commutation_relations>.
  [ref: wikipedia_angular_momentum_operator]
* Wikipedia, Angular momentum operator, section Angular momentum as the generator of rotations, the
  rotation operator `exp(-I θ J / ℏ)` and the split of the angular momentum into orbital and spin
  parts.
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Angular_momentum_as_the_generator_of_rotations>.
  [ref: wikipedia_angular_momentum_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory MatrixGroups Complex
open scoped Lorentz.Vector

variable {q : Vector 3} (μ : Measure (MulAction.orbit (restricted 3) q)) (n : ℕ)

/-!

## A. The spin operators

-/

/-- The spin operator along the coordinate axis `i` for a particle of spin `n / 2`. It applies the
spin matrix along this axis to the spin state at every four-momentum of the orbit. The states are
the square-integrable wave functions on the orbit of the reference momentum `q`, for the
measure `μ`. -/
def spinOperator (i : Fin 3) :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ :=
  (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i)).compLpL 2 μ

/-- At almost every four-momentum `k`, the spin operator along the axis `i` applies the spin
matrix along this axis to the spin state of the wave function at `k`. -/
lemma coeFn_spinOperator (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    spinOperator μ n i f =ᵐ[μ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i) (f k) :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-!

## B. The spin algebra

-/

/-- The spin operator along the axis `i` is symmetric. For any two states `f` and `g`, the inner
product of the spin operator applied to `f` with `g` equals the inner product of `f` with the spin
operator applied to `g`. -/
lemma inner_spinOperator_left (i : Fin 3) (f g : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    inner ℂ (spinOperator μ n i f) g = inner ℂ f (spinOperator μ n i g) := by
  have h : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (lorentzAlgebra.spinMatrix n i)) :=
    (lorentzAlgebra.isHermitian_spinMatrix n i).isSelfAdjoint.map _
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spinOperator μ n i f, coeFn_spinOperator μ n i g] with k hf hg
  rw [hf, hg]
  exact h.isSymmetric (f k) (g k)

/-- The spin operator along each coordinate axis is self-adjoint, so the spin component along each
axis is an observable. -/
lemma isSelfAdjoint_spinOperator (i : Fin 3) : IsSelfAdjoint (spinOperator μ n i) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (inner_spinOperator_left μ n i)

/-- The spin operators obey the angular momentum commutation relations. The commutator of the spin
operators along the axes `i` and `i + 1`, applied to a state `f`, is the imaginary unit `I` times
the spin operator along the axis `i + 2` applied to `f`. -/
lemma spinOperator_spinOperator_sub_spinOperator_spinOperator (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    spinOperator μ n i (spinOperator μ n (i + 1) f) -
        spinOperator μ n (i + 1) (spinOperator μ n i f) = I • spinOperator μ n (i + 2) f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (spinOperator μ n i (spinOperator μ n (i + 1) f))
      (spinOperator μ n (i + 1) (spinOperator μ n i f)),
    coeFn_spinOperator μ n i (spinOperator μ n (i + 1) f),
    coeFn_spinOperator μ n (i + 1) (spinOperator μ n i f),
    coeFn_spinOperator μ n i f, coeFn_spinOperator μ n (i + 1) f,
    Lp.coeFn_smul I (spinOperator μ n (i + 2) f), coeFn_spinOperator μ n (i + 2) f]
    with k h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, h6, Pi.smul_apply, h7, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← sub_apply,
    ← map_sub, lorentzAlgebra.spinMatrix_mul_spinMatrix_sub_spinMatrix_mul_spinMatrix, map_smul,
    smul_apply]

/-- The square of the total spin of a particle of spin `j = n / 2` is `j (j + 1)`. Applying the
spin operator along each coordinate axis twice to a state `f`, and summing over the axes, gives
`f` times `j (j + 1)`. -/
lemma sum_spinOperator_spinOperator (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    ∑ i, spinOperator μ n i (spinOperator μ n i f) = ((n / 2 : ℂ) * (n / 2 + 1)) • f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
      spinOperator μ n i (spinOperator μ n i f),
    ae_all_iff.2 fun i => coeFn_spinOperator μ n i (spinOperator μ n i f),
    ae_all_iff.2 fun i => coeFn_spinOperator μ n i f,
    Lp.coeFn_smul ((n / 2 : ℂ) * (n / 2 + 1)) f] with k h1 h2 h3 h4
  rw [h1, h4, Finset.sum_apply, Pi.smul_apply]
  simp only [h2, h3]
  simp only [← mul_apply_eq_comp, ← map_mul]
  rw [← sum_apply, ← map_sum, lorentzAlgebra.sum_spinMatrix_mul_self, map_smul,
    map_one, smul_apply, one_apply_eq_self]

/-- Take a state of a particle of spin `n / 2` whose spin state at almost every four-momentum is a
multiple of the basis state with index `l`. It has the definite spin component `n / 2 - l` along
the z axis. The spin operator along the z axis multiplies it by `n / 2 - l`. -/
lemma spinOperator_two_of_ae_apply_eq_zero (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ k ∂μ, ∀ l', l' ≠ l → f k l' = 0) :
    spinOperator μ n 2 f = (n / 2 - l : ℂ) • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_spinOperator μ n 2 f, Lp.coeFn_smul (n / 2 - l : ℂ) f, hf]
    with k h1 h2 h3
  rw [h1, h2, Pi.smul_apply]
  ext l'
  rw [PiLp.smul_apply, Matrix.ofLp_toEuclideanCLM, lorentzAlgebra.spinMatrix_two,
    Matrix.mulVec_diagonal, smul_eq_mul]
  rcases eq_or_ne l' l with rfl | h
  · rfl
  · rw [h3 l' h, mul_zero, mul_zero]

/-!

## C. Spin and four-momentum

-/

/-- The spin operator along the axis `i` keeps the domain of the four-momentum operator along the
four-vector `a`. -/
lemma spinOperator_mem_domain_fourMomentumOperator (i : Fin 3) (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ} (hf : f ∈ (fourMomentumOperator μ a).domain) :
    spinOperator μ n i f ∈ (fourMomentumOperator μ a).domain := by
  refine (ContinuousLinearMap.comp_memLp' (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
    (lorentzAlgebra.spinMatrix n i)) ((mem_domain_fourMomentumOperator_iff μ a f).1 hf)).ae_eq ?_
  filter_upwards [coeFn_spinOperator μ n i f] with k hk
  rw [Function.comp_apply, map_smul, hk]

/-- The spin commutes with the four-momentum. The four-momentum operator along the four-vector `a`
applied to the spin operator along the axis `i` of a state `f` is the spin operator applied to the
four-momentum operator of `f`. -/
lemma fourMomentumOperator_spinOperator (i : Fin 3) (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin (n + 1))) μ a).domain) :
    fourMomentumOperator μ a ⟨_, spinOperator_mem_domain_fourMomentumOperator μ n i a f.2⟩ =
      spinOperator μ n i (fourMomentumOperator μ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ a
      ⟨_, spinOperator_mem_domain_fourMomentumOperator μ n i a f.2⟩,
    coeFn_spinOperator μ n i (fourMomentumOperator μ a f), coeFn_spinOperator μ n i f,
    coeFn_fourMomentumOperator μ a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-!

## D. Poincaré transformations of the spin

-/

section MassiveOrbit

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The spin commutes with translations. Let `f` be a massive state of spin `n / 2`. Applying the
spin operator along the axis `i` and then translating by the four-vector `a` gives the same state
as translating first. Here `ℏ` is the reduced Planck constant and `c` the speed of light. -/
lemma inducedUnitaryRepresentationSpin_ofTranslation_spinOperator (a : SpaceTime 3) (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation a) (spinOperator μₘ n i f) =
      spinOperator μₘ n i (inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation a) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin_ofTranslation ℏ c hm n a
      (spinOperator μₘ n i f),
    coeFn_spinOperator μₘ n i f,
    coeFn_spinOperator μₘ n i (inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation a) f),
    coeFn_inducedUnitaryRepresentationSpin_ofTranslation ℏ c hm n a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- The spin operators of a massive particle of spin `n / 2` transform as a vector under rotations.
Let `R` be a lifted rotation in the little group `SU(2)` of the rest momentum. Write `S_i` for the
spin operator along the axis `i`. Write `Λ_{ji}` for the entry of `toLorentzGroup R` in row
`Sum.inr j` and column `Sum.inr i`. Rotating `S_i f` by `R`, for a state `f`, gives
`∑ j, Λ_{ji} • S_j` applied to the rotated state. -/
lemma inducedUnitaryRepresentationSpin_ofSL2C_spinOperator {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) (spinOperator μₘ n i f) =
      ∑ j, ((toLorentzGroup R).1 (Sum.inr j) (Sum.inr i) : ℂ) •
        spinOperator μₘ n j (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem ℏ c hm n hR
      (spinOperator μₘ n i f),
    (measurePreserving_smul (toRestrictedLorentzGroup R⁻¹) μₘ).quasiMeasurePreserving.ae
      (coeFn_spinOperator μₘ n i f),
    Lp.coeFn_finsetSum Finset.univ fun j => ((toLorentzGroup R).1 (Sum.inr j) (Sum.inr i) : ℂ) •
      spinOperator μₘ n j (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f),
    ae_all_iff.2 fun j => Lp.coeFn_smul ((toLorentzGroup R).1 (Sum.inr j) (Sum.inr i) : ℂ)
      (spinOperator μₘ n j (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f)),
    ae_all_iff.2 fun j => coeFn_spinOperator μₘ n j
      (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f),
    coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem ℏ c hm n hR f]
    with k h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, Finset.sum_apply, spinRepresentation_toEuclideanCLM_spinMatrix_apply hm.ne']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h4, Pi.smul_apply, h5, h6]

/-- A rotation is the exponential of the spin operator after the orbital part. Let `f` be a massive
state of spin `n / 2`. The lifted rotation by the angle `θ` about the coordinate axis `i` first
moves the four-momenta of `f` without turning its spin. This is the induced representation with
the trivial action on the spin states. Then it applies `exp(-(θ * I) • S)`, with `S` the spin
operator along the axis `i` and `I` the imaginary unit. -/
lemma inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis (i : Fin 3) (θ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C (rotationAxis i θ)) f =
      NormedSpace.exp (-(θ * I) • spinOperator μₘ n i)
        (inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
          (Representation.trivial ℂ _ _) continuous_snd (fun _ _ => rfl) μₘ
          (ofSL2C (rotationAxis i θ)) f) := by
  have hcont : Continuous (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  have hexp : NormedSpace.exp (-(θ * I) • spinOperator μₘ n i) =
      (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (NormedSpace.exp (-(θ * I) • lorentzAlgebra.spinMatrix n i))).compLpL 2 μₘ := by
    open scoped Matrix.Norms.Operator in
    have h := NormedSpace.map_exp _ hcont (-(θ * I) • lorentzAlgebra.spinMatrix n i)
    rw [spinOperator, ← ContinuousLinearMap.smul_compLpL, ← map_smul,
      ← ContinuousLinearMap.exp_compLpL, ← h]
    rfl
  rw [hexp]
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem ℏ c hm n
      (rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' i θ) f,
    ContinuousLinearMap.coeFn_compLpL (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (NormedSpace.exp (-(θ * I) • lorentzAlgebra.spinMatrix n i)))
      (inducedUnitaryRepresentation ℏ (standardBoost c hm)
      (measurable_coe_standardBoost hm) (Representation.trivial ℂ _ _) continuous_snd
      (fun _ _ => rfl) μₘ (ofSL2C (rotationAxis i θ)) f),
    coeFn_inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
      (Representation.trivial ℂ _ _) continuous_snd (fun _ _ => rfl) μₘ
      (ofSL2C (rotationAxis i θ)) f] with k h1 h2 h3
  rw [h1, h2, h3, inducedRepresentation_ofSL2C_apply, Representation.trivial_apply,
    spinRepresentation_rotationAxis hm.ne']

end MassiveOrbit

end Lorentz.ISL2C
