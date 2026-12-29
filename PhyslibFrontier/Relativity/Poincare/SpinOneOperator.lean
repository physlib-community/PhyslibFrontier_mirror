/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinOne
public import PhyslibFrontier.Relativity.Poincare.SpinOperator
/-!

# The spin operators of a massive particle of spin one on polarization vectors

## i. Overview

A massive particle of spin one, such as the `W` and `Z` bosons, can be described by a complex
polarization vector at each four-momentum, an element of `ℂ³`. Here `ℂ³` is
`EuclideanSpace ℂ (Fin 3)`. The spin-one matrix `lorentzAlgebra.spinOneMatrix i` gives the spin
component along the coordinate axis `i` of a polarization vector, in units of the reduced Planck
constant `ℏ`. Its entries are `-I ε_{ijk}`, with `I` the imaginary unit and `ε` the Levi-Civita
symbol. The spin operator `Lorentz.ISL2C.spinOneOperator μ i` applies this matrix to the
polarization vector at every four-momentum. It acts on the square-integrable wave functions on a
momentum orbit, for a measure `μ` on the orbit. It is a bounded operator.

These spin operators are observables. They obey the angular momentum commutation relations, and
the square of the total spin is `2 = j (j + 1)`, for `j = 1`. A wave function whose polarization
at almost every momentum points along the z axis has spin component `0` along this axis. A wave
function whose polarization is the circular polarization `![1, s * I, 0]`, with the sign
`s = ± 1`, has spin component `s`. The spin commutes with the four-momentum.

The same particle is described with spin states, the amplitudes of spin component `1`, `0` and
`-1` along the z axis. There the spin operators are `Lorentz.ISL2C.spinOperator μ 2 i`. The change
to the spherical basis `Lorentz.Vector.spinOneEquiv`, applied at each momentum by
`Lorentz.ISL2C.inducedUnitaryRepresentationCongr`, carries one description to the other. It turns
the spin operators on polarization vectors into the spin operators on spin states. So the spin
component along each axis is the same observable in both descriptions.

On the massive positive-energy mass shell the states transform by
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne`, with the standard boosts. Translations
commute with the spin operators. Through the change of basis, the spin operators transform as a
vector under rotations, as the spin operators on spin states do. A rotation by the angle `θ` about
a unit vector `u` acts in two steps. First it moves the four-momenta without turning the
polarization. This is the action of the induced representation with the trivial action on the
polarization vectors, the orbital part. Then it turns the polarization by
`exp(-(θ * I) • ∑ i, u i • S_i)`, with `S_i` the spin operator along the axis `i`.

## ii. Key results

- `Lorentz.ISL2C.spinOneOperator` : the spin operator along a coordinate axis on polarization
  vectors.
- `Lorentz.ISL2C.coeFn_spinOneOperator` : it applies the spin-one matrix at every four-momentum.
- `Lorentz.ISL2C.isSelfAdjoint_spinOneOperator` : it is self-adjoint.
- `Lorentz.ISL2C.spinOneOperator_spinOneOperator_sub_spinOneOperator_spinOneOperator` : the
  angular momentum commutation relations.
- `Lorentz.ISL2C.sum_spinOneOperator_spinOneOperator` : the square of the total spin is `2`.
- `Lorentz.ISL2C.spinOneOperator_two_eq_zero_of_ae_eq_smul_single_two` and
  `Lorentz.ISL2C.spinOneOperator_two_eq_smul_of_ae_eq_smul_toLp` : polarization along the z axis and
  circular polarization have definite spin along the z axis.
- `Lorentz.ISL2C.fourMomentumOperator_spinOneOperator` : the spin commutes with the four-momentum.
- `Lorentz.ISL2C.inducedUnitaryRepresentationCongr_spinOneOperator` : the change to spin states
  turns these spin operators into the spin operators of spin `1`.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne_ofTranslation_spinOneOperator` : the spin
  commutes with translations.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne_ofSL2C_spinOneOperator` : the spin operators
  transform as a vector under rotations.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation` : a rotation about
  any axis is the exponential of the spin component along the axis after the orbital part.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne_ofSL2C_rotationAxis` : the same about a
  coordinate axis.

## iii. Table of contents

- A. The spin operators on polarization vectors
- B. The spin algebra
- C. Spin and four-momentum
- D. Polarization vectors and spin states
- E. Poincaré transformations of the spin

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (73), the
  commutation relations of the spin operators and their commuting with the four-momentum.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E73>. [ref: polyzou2012_spin]
* Wikipedia contributors, 3D rotation group, section Lie algebra (the generators of rotations of
  spatial vectors as `3 × 3` matrices; the spin-one matrices are `I` times them).
  <https://en.wikipedia.org/wiki/3D_rotation_group#Lie_algebra>.
  [ref: wikipedia_3d_rotation_group]
* Wikipedia contributors, Angular momentum operator, section Commutation relations and section
  Angular momentum as the generator of rotations (the rotation `exp(-I φ J_n / ħ)` and the split
  of the angular momentum into orbital and spin parts).
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Commutation_relations>,
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Angular_momentum_as_the_generator_of_rotations>.
  [ref: wikipedia_angular_momentum_operator]
* Wikipedia, Spherical basis, section "Basis definition", the spherical components of a vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory MatrixGroups Complex
open scoped Lorentz.Vector

variable {q : Vector 3} (μ : Measure (MulAction.orbit (restricted 3) q))

/-!

## A. The spin operators on polarization vectors

-/

/-- The spin operator along the coordinate axis `i` for a particle of spin one with polarization
vectors. It applies the spin-one matrix along this axis to the polarization vector at every
four-momentum of the orbit. The states are the square-integrable wave functions on the orbit of
the reference momentum `q`, for the measure `μ`. -/
def spinOneOperator (i : Fin 3) :
    Lp (EuclideanSpace ℂ (Fin 3)) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin 3)) 2 μ :=
  (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (lorentzAlgebra.spinOneMatrix i)).compLpL 2 μ

/-- At almost every four-momentum `k`, the spin operator along the axis `i` applies the spin-one
matrix along this axis to the polarization vector of the wave function at `k`. -/
lemma coeFn_spinOneOperator (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) :
    spinOneOperator μ i f =ᵐ[μ] fun k =>
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (lorentzAlgebra.spinOneMatrix i) (f k) :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-!

## B. The spin algebra

-/

/-- The spin operator along the axis `i` is symmetric. For any two states `f` and `g`, the inner
product of the spin operator applied to `f` with `g` equals the inner product of `f` with the spin
operator applied to `g`. -/
lemma inner_spinOneOperator_left (i : Fin 3) (f g : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) :
    inner ℂ (spinOneOperator μ i f) g = inner ℂ f (spinOneOperator μ i g) := by
  have h : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      (lorentzAlgebra.spinOneMatrix i)) :=
    (lorentzAlgebra.isHermitian_spinOneMatrix i).isSelfAdjoint.map _
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spinOneOperator μ i f, coeFn_spinOneOperator μ i g] with k hf hg
  rw [hf, hg]
  exact h.isSymmetric (f k) (g k)

/-- The spin operator along each coordinate axis is self-adjoint, so the spin component of the
polarization along each axis is an observable. -/
lemma isSelfAdjoint_spinOneOperator (i : Fin 3) : IsSelfAdjoint (spinOneOperator μ i) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (inner_spinOneOperator_left μ i)

/-- The spin operators on polarization vectors obey the angular momentum commutation relations.
The commutator of the spin operators along the axes `i` and `i + 1`, applied to a state `f`, is the
imaginary unit `I` times the spin operator along the axis `i + 2` applied to `f`. -/
lemma spinOneOperator_spinOneOperator_sub_spinOneOperator_spinOneOperator (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) :
    spinOneOperator μ i (spinOneOperator μ (i + 1) f) -
        spinOneOperator μ (i + 1) (spinOneOperator μ i f) = I • spinOneOperator μ (i + 2) f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (spinOneOperator μ i (spinOneOperator μ (i + 1) f))
      (spinOneOperator μ (i + 1) (spinOneOperator μ i f)),
    coeFn_spinOneOperator μ i (spinOneOperator μ (i + 1) f),
    coeFn_spinOneOperator μ (i + 1) (spinOneOperator μ i f),
    coeFn_spinOneOperator μ i f, coeFn_spinOneOperator μ (i + 1) f,
    Lp.coeFn_smul I (spinOneOperator μ (i + 2) f), coeFn_spinOneOperator μ (i + 2) f]
    with k h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, h6, Pi.smul_apply, h7, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← sub_apply, ← map_sub,
    lorentzAlgebra.spinOneMatrix_mul_spinOneMatrix_sub_spinOneMatrix_mul_spinOneMatrix, map_smul,
    smul_apply]

/-- The square of the total spin of a particle of spin one is `2 = j (j + 1)`, for `j = 1`.
Applying the spin operator along each coordinate axis twice to a state `f`, and summing over the
axes, gives `2 • f`. -/
lemma sum_spinOneOperator_spinOneOperator (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) :
    ∑ i, spinOneOperator μ i (spinOneOperator μ i f) = (2 : ℂ) • f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
      spinOneOperator μ i (spinOneOperator μ i f),
    ae_all_iff.2 fun i => coeFn_spinOneOperator μ i (spinOneOperator μ i f),
    ae_all_iff.2 fun i => coeFn_spinOneOperator μ i f,
    Lp.coeFn_smul (2 : ℂ) f] with k h1 h2 h3 h4
  rw [h1, h4, Finset.sum_apply, Pi.smul_apply]
  simp only [h2, h3]
  simp only [← mul_apply_eq_comp, ← map_mul]
  rw [← sum_apply, ← map_sum, lorentzAlgebra.sum_spinOneMatrix_mul_self, map_smul,
    map_one, smul_apply, one_apply_eq_self]

/-- A state whose polarization at almost every four-momentum points along the z axis has spin
component `0` along that axis, so the spin operator along the z axis sends it to zero. -/
lemma spinOneOperator_two_eq_zero_of_ae_eq_smul_single_two (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ)
    (hf : ∀ᵐ k ∂μ, ∃ a : ℂ, f k = a • EuclideanSpace.single 2 1) :
    spinOneOperator μ 2 f = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_spinOneOperator μ 2 f, Lp.coeFn_zero (EuclideanSpace ℂ (Fin 3)) 2 μ, hf]
    with k h1 h2 h3
  obtain ⟨a, ha⟩ := h3
  rw [h1, h2, ha, map_smul, Pi.zero_apply, smul_eq_zero]
  refine Or.inr ?_
  ext j
  rw [Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
    lorentzAlgebra.spinOneMatrix_two_mulVec_single_two]
  rfl

/-- A state whose polarization at almost every four-momentum is a multiple of the circular
polarization vector `![1, s * I, 0]` has spin component `s` along the z axis, so the spin operator
along the z axis multiplies it by `s`. Here `s = ± 1` is a sign and `I` is the imaginary unit. -/
lemma spinOneOperator_two_eq_smul_of_ae_eq_smul_toLp (s : ℤˣ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ)
    (hf : ∀ᵐ k ∂μ, ∃ a : ℂ, f k = a • WithLp.toLp 2 ![1, s * I, 0]) :
    spinOneOperator μ 2 f = (s : ℂ) • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_spinOneOperator μ 2 f, Lp.coeFn_smul (s : ℂ) f, hf] with k h1 h2 h3
  obtain ⟨a, ha⟩ := h3
  rw [h1, h2, Pi.smul_apply, ha, map_smul, smul_comm]
  congr 1
  ext j
  rw [Matrix.ofLp_toEuclideanCLM, lorentzAlgebra.spinOneMatrix_two_mulVec_one_I_zero]
  rfl

/-!

## C. Spin and four-momentum

-/

/-- The spin operator along the axis `i` keeps the domain of the four-momentum operator along the
four-vector `a`. -/
lemma spinOneOperator_mem_domain_fourMomentumOperator (i : Fin 3) (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ} (hf : f ∈ (fourMomentumOperator μ a).domain) :
    spinOneOperator μ i f ∈ (fourMomentumOperator μ a).domain := by
  refine (ContinuousLinearMap.comp_memLp' (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
    (lorentzAlgebra.spinOneMatrix i)) ((mem_domain_fourMomentumOperator_iff μ a f).1 hf)).ae_eq ?_
  filter_upwards [coeFn_spinOneOperator μ i f] with k hk
  rw [Function.comp_apply, map_smul, hk]

/-- The spin commutes with the four-momentum. The four-momentum operator along the four-vector `a`
applied to the spin operator along the axis `i` of a state `f` is the spin operator applied to the
four-momentum operator of `f`. -/
lemma fourMomentumOperator_spinOneOperator (i : Fin 3) (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin 3)) μ a).domain) :
    fourMomentumOperator μ a ⟨_, spinOneOperator_mem_domain_fourMomentumOperator μ i a f.2⟩ =
      spinOneOperator μ i (fourMomentumOperator μ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ a
      ⟨_, spinOneOperator_mem_domain_fourMomentumOperator μ i a f.2⟩,
    coeFn_spinOneOperator μ i (fourMomentumOperator μ a f), coeFn_spinOneOperator μ i f,
    coeFn_fourMomentumOperator μ a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-!

## D. Polarization vectors and spin states

-/

section SpinStates

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : m ≠ 0)
  (L : StandardLorentzTransformation (restMomentum c m)) (hL : Measurable fun p => (L p).1)
  (μ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3)
    (restMomentum c m : Vector 3)) μ]

/-- Changing from polarization vectors to spin states, by `spinOneEquiv` at each momentum, turns
the spin operator along the axis `i` into the spin operator of spin `1` along `i`. Applying the
spin operator on polarization vectors and then changing to spin states gives the same state as
changing first and then applying the spin operator on spin states. -/
lemma inducedUnitaryRepresentationCongr_spinOneOperator (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) :
    inducedUnitaryRepresentationCongr ℏ L hL (spinOneEquiv c hm) (norm_spinOneEquiv_apply hm)
        (continuous_spinOneRepresentation_apply hm) (norm_spinOneRepresentation_apply hm)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) μ
        (spinOneOperator μ i f) =
      spinOperator μ 2 i (inducedUnitaryRepresentationCongr ℏ L hL (spinOneEquiv c hm)
        (norm_spinOneEquiv_apply hm) (continuous_spinOneRepresentation_apply hm)
        (norm_spinOneRepresentation_apply hm) continuous_spinRepresentation_apply
        (norm_spinRepresentation_apply hm) μ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationCongr ℏ L hL (spinOneEquiv c hm)
      (norm_spinOneEquiv_apply hm) (continuous_spinOneRepresentation_apply hm)
      (norm_spinOneRepresentation_apply hm) continuous_spinRepresentation_apply
      (norm_spinRepresentation_apply hm) μ (spinOneOperator μ i f),
    coeFn_spinOneOperator μ i f,
    coeFn_spinOperator μ 2 i (inducedUnitaryRepresentationCongr ℏ L hL (spinOneEquiv c hm)
      (norm_spinOneEquiv_apply hm) (continuous_spinOneRepresentation_apply hm)
      (norm_spinOneRepresentation_apply hm) continuous_spinRepresentation_apply
      (norm_spinRepresentation_apply hm) μ f),
    coeFn_inducedUnitaryRepresentationCongr ℏ L hL (spinOneEquiv c hm)
      (norm_spinOneEquiv_apply hm) (continuous_spinOneRepresentation_apply hm)
      (norm_spinOneRepresentation_apply hm) continuous_spinRepresentation_apply
      (norm_spinRepresentation_apply hm) μ f] with k h1 h2 h3 h4
  rw [h1, inducedRepresentationCongr_apply, h2, h3, h4, inducedRepresentationCongr_apply,
    spinOneEquiv_toEuclideanCLM_spinOneMatrix_apply]

end SpinStates

/-!

## E. Poincaré transformations of the spin

-/

section MassiveOrbit

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The spin commutes with translations. For a massive spin-one state `f`, translating by the
four-vector `a` after the spin operator along the axis `i` gives the same state as translating
first. -/
lemma inducedUnitaryRepresentationSpinOne_ofTranslation_spinOneOperator (a : SpaceTime 3)
    (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation a) (spinOneOperator μₘ i f) =
      spinOneOperator μₘ i (inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation a) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOne_ofTranslation ℏ c hm a
      (spinOneOperator μₘ i f),
    coeFn_spinOneOperator μₘ i f,
    coeFn_spinOneOperator μₘ i (inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation a) f),
    coeFn_inducedUnitaryRepresentationSpinOne_ofTranslation ℏ c hm a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- The spin operators on polarization vectors transform as a vector under a lifted rotation `R`
in the little group `SU(2)` of the rest momentum. Here `f` is a massive spin-one state and `S_i`
is the spin operator along the axis `i`. Rotating the state `S_i f` gives the sum over the axes `j`
of the spatial `(j, i)` entry of the Lorentz matrix `toLorentzGroup R` times `S_j` applied to the
rotated state `f`. -/
lemma inducedUnitaryRepresentationSpinOne_ofSL2C_spinOneOperator {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) (spinOneOperator μₘ i f) =
      ∑ j, ((toLorentzGroup R).1 (Sum.inr j) (Sum.inr i) : ℂ) •
        spinOneOperator μₘ j (inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) f) := by
  set e := inducedUnitaryRepresentationCongr ℏ (standardBoost c hm)
    (measurable_coe_standardBoost hm) (spinOneEquiv c hm.ne') (norm_spinOneEquiv_apply hm.ne')
    (continuous_spinOneRepresentation_apply hm.ne') (norm_spinOneRepresentation_apply hm.ne')
    continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ with he
  refine EquivLike.injective e ?_
  rw [map_sum, ← inducedUnitaryRepresentationSpin_two_inducedUnitaryRepresentationCongr, he,
    inducedUnitaryRepresentationCongr_spinOneOperator,
    inducedUnitaryRepresentationSpin_ofSL2C_spinOperator 2 ℏ c hm hR,
    inducedUnitaryRepresentationSpin_two_inducedUnitaryRepresentationCongr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inducedUnitaryRepresentationCongr_spinOneOperator]

/-- The lifted rotation by the angle `θ` about the unit vector `u` first moves the four-momenta of
a massive spin-one state without turning its polarization, the orbital part. It then applies
`exp(-(θ * I) • ∑ i, u i • S_i)`, with `S_i` the spin operator along the axis `i` and `I` the
imaginary unit. -/
lemma inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C (axisAngleRotation u hu θ)) f =
      NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • spinOneOperator μₘ i)
        (inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
          (Representation.trivial ℂ _ _) continuous_snd (fun _ _ => rfl) μₘ
          (ofSL2C (axisAngleRotation u hu θ)) f) := by
  have hcont : Continuous (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  have hsum : ∑ i, (u i : ℂ) • spinOneOperator μₘ i =
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (∑ i, (u i : ℂ) • lorentzAlgebra.spinOneMatrix i)).compLpL 2 μₘ := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
      ContinuousLinearMap.add_compLpL, ContinuousLinearMap.add_compLpL,
      ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.smul_compLpL,
      ContinuousLinearMap.smul_compLpL]
    rfl
  have hexp : NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • spinOneOperator μₘ i) =
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • lorentzAlgebra.spinOneMatrix i))).compLpL
          2 μₘ := by
    open scoped Matrix.Norms.Operator in
    have h := NormedSpace.map_exp _ hcont
      (-(θ * I) • ∑ i, (u i : ℂ) • lorentzAlgebra.spinOneMatrix i)
    rw [hsum, ← ContinuousLinearMap.smul_compLpL, ← map_smul, ← ContinuousLinearMap.exp_compLpL,
      ← h]
    rfl
  rw [hexp]
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem ℏ c hm
      ((mem_comap_stabilizer_restMomentum_iff (c := c) hm.ne' _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup u hu θ)) f,
    ContinuousLinearMap.coeFn_compLpL (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      (NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • lorentzAlgebra.spinOneMatrix i)))
      (inducedUnitaryRepresentation ℏ (standardBoost c hm)
      (measurable_coe_standardBoost hm) (Representation.trivial ℂ _ _) continuous_snd
      (fun _ _ => rfl) μₘ (ofSL2C (axisAngleRotation u hu θ)) f),
    coeFn_inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
      (Representation.trivial ℂ _ _) continuous_snd (fun _ _ => rfl) μₘ
      (ofSL2C (axisAngleRotation u hu θ)) f] with k h1 h2 h3
  rw [h1, h2, h3, inducedRepresentation_ofSL2C_apply, Representation.trivial_apply,
    spinOneRepresentation_axisAngleRotation_eq_toEuclideanCLM hm.ne']

/-- The lifted rotation by the angle `θ` about the coordinate axis `i` first moves the
four-momenta of a massive spin-one state without turning its polarization, the orbital part. It
then applies `exp(-(θ * I) • S)`, with `S` the spin operator along the axis `i` and `I` the
imaginary unit. -/
lemma inducedUnitaryRepresentationSpinOne_ofSL2C_rotationAxis (i : Fin 3) (θ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C (rotationAxis i θ)) f =
      NormedSpace.exp (-(θ * I) • spinOneOperator μₘ i)
        (inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
          (Representation.trivial ℂ _ _) continuous_snd (fun _ _ => rfl) μₘ
          (ofSL2C (rotationAxis i θ)) f) := by
  rw [← axisAngleRotation_single i (by simp [Pi.single_apply]) θ,
    inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation]
  rw [Finset.sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, Complex.ofReal_zero]
    exact zero_smul ℂ (spinOneOperator μₘ j)) (by simp), Pi.single_eq_same, Complex.ofReal_one,
    one_smul ℂ (spinOneOperator μₘ i)]

end MassiveOrbit

end Lorentz.ISL2C
