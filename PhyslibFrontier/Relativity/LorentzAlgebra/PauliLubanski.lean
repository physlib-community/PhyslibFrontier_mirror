/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basis
public import PhyslibFrontier.Relativity.LorentzAlgebra.AdjointAction
public import PhyslibFrontier.Relativity.LorentzAlgebra.Coordinates
public import PhyslibFrontier.Relativity.LorentzAlgebra.ExponentialMap
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# The Pauli–Lubanski vector at a fixed four-momentum

## i. Overview

The Pauli–Lubanski vector `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ` combines the Lorentz generators `M_{νρ}`
with the four-momentum `P_σ`. Its square is a Casimir of the Poincaré algebra, and labels the spin
or helicity of a particle in Wigner's classification.

On states of a definite four-momentum `p` the momentum operators act by the numbers `p^σ`. There
the Pauli–Lubanski vector is a combination of Lorentz generators alone, with coefficients taken
from `p`. We define this combination, `lorentzAlgebra.pauliLubanski p μ`, as an element of
Physlib's Lorentz algebra, and write `W^μ` for it. In a representation of the Poincaré group, the
component `W^μ` acts on the states of momentum `p` as the image of this element.

In terms of the rotation generators `J_i` (Physlib's `rotation i`) and the boost generators `K_i`
(Physlib's `boost i`), the components are `W⁰ = p⃗ · J⃗` and `W⃗ = p⁰ J⃗ - p⃗ × K⃗`. Physlib's
generators are real matrices, so no factor `i` appears. The cross product is written out with the
cyclic indices `i + 1` and `i + 2` modulo `3`.

The key property is that every component `W^μ` annihilates `p`. So it generates Lorentz
transformations that leave `p` unchanged, that is, the little group of `p`. The components are
also orthogonal to `p` in the Minkowski metric.

At rest, `p = (m c, 0)`, the time component vanishes and `W⃗ = m c J⃗`. So up to the factor `m c`
the Pauli–Lubanski vector is the angular momentum of the particle at rest, its spin. Its
components obey the rotation algebra, the Lie algebra of the massive little group. They
exponentiate to the rotations about the coordinate axes, lifted to `SU(2)` by
`Lorentz.SL2C.rotationAxis`.

Spatial indices run over `0, 1, 2` for the `x`, `y` and `z` axes, as in the code. For a massless
four-momentum of energy `E` along the `z` axis, the time component and the `z` component are both
`(E / c) J₂`, with `c` the speed of light. This is the generator of rotations about the direction
of motion, whose eigenvalues give the helicity. The two transverse components, along `x` and `y`,
are `(E / c) (J₀ + K₁)` and `(E / c) (J₁ - K₀)`. They commute with each other and are rotated into
each other by `W⁰`. They generate the null rotations, and together with `W⁰` they
form the Lie algebra of the Euclidean group of the plane, the massless little group.

The massless little group is defined in `SL(2, ℂ)`, through the axial rotations
(`Lorentz.Vector.axialRotation`) and the null rotations (`Lorentz.Vector.nullRotation`). These
generators exponentiate to the Lorentz images of its elements. The time component, with the
parameter `t`, generates the rotation by the angle `t E / c` about the direction of motion. Its
lift is the axial rotation of the phase `exp(i t E / (2 c))`. Write `W_x` and `W_y` for the `x`
and `y` components. The null rotation by a complex number `z` lifts
`exp((c / E) (-z.im W_x + z.re W_y))`. These combinations cube to zero, so their exponentials
have only three terms.

Finally, the Pauli–Lubanski vector is Lorentz covariant. Contract its components with a
four-vector `u` to get a single Lorentz generator. Apply it to a four-vector `v` and pair the
result with a four-vector `w` in the Minkowski product. This gives the determinant of the
components of `u`, `p`, `w` and `v`. So the Pauli–Lubanski vector is the Levi-Civita symbol
contracted with the four-momentum, as in `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ`. A Lorentz transformation
`Λ` multiplies this determinant by the determinant of `Λ`. Write `Λ^μ_ν` for the matrix entry
`Λ.1 μ ν`. Then the component `W^μ` at `Λ • p` is `det Λ Λ^μ_ν Λ W^ν Λ⁻¹`, summed over `ν`,
with `W^ν` taken at `p`. For proper
transformations it transforms as a four-vector, with the generators conjugated by `Λ`. Improper
transformations, such as parity, add a minus sign: the Pauli–Lubanski vector is a pseudovector.
For `Λ` in the little group of `p`, conjugation by `Λ` turns the components of the
Pauli–Lubanski vector into combinations of each other.

The same covariance holds for the Lie algebra. The bracket of a Lorentz generator `X` with `W^ν`
has two terms. One is `W^ν` at the four-vector `X p`, the change of `p` under `X`. The other acts
on the index of `W` with the matrix of `X`, as for any four-vector. A generator of the little
group of `p` keeps `p` fixed, so only the second term remains. The components of `W` are such
generators. So they close under the bracket: they span a Lie algebra of generators of the little
group.

## ii. Key results

- `lorentzAlgebra.pauliLubanski` : the Pauli–Lubanski vector at a fixed four-momentum, as Lorentz
  generators.
- `lorentzAlgebra.pauliLubanski_mulVec_eq_zero` : each component annihilates the four-momentum.
- `lorentzAlgebra.exp_smul_pauliLubanski_mem_stabilizer` : each component generates
  transformations in the little group of the four-momentum.
- `lorentzAlgebra.sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero` : the Pauli–Lubanski vector is
  orthogonal to the four-momentum.
- `lorentzAlgebra.pauliLubanski_restMomentum_inr` : at rest, the Pauli–Lubanski vector is `m c`
  times the rotation generators.
- `lorentzAlgebra.lie_pauliLubanski_restMomentum` : at rest its components obey the rotation
  algebra.
- `lorentzAlgebra.exp_smul_pauliLubanski_restMomentum_inr` : at rest its components generate the
  spin rotations about the coordinate axes.
- `lorentzAlgebra.pauliLubanski_masslessMomentum_inl` : for a massless four-momentum along `z`,
  the time component generates rotations about the direction of motion.
- `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inr_zero_inr_one_eq_zero`,
  `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inl_inr_zero`,
  `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inl_inr_one` : the massless components obey
  the Lie algebra of the Euclidean group of the plane.
- `lorentzAlgebra.exp_smul_pauliLubanski_masslessMomentum_inl` : the time component generates
  the axial rotations.
- `lorentzAlgebra.exp_smul_add_smul_pauliLubanski_masslessMomentum` : the transverse components
  generate the null rotations.
- `lorentzAlgebra.minkowskiProduct_sum_smul_pauliLubanski_mulVec` : the Pauli–Lubanski vector is
  the Levi-Civita symbol, written as a determinant, contracted with the four-momentum.
- `lorentzAlgebra.sum_smul_val_pauliLubanski_lorentzGroup_smul` : the contraction of the
  Pauli–Lubanski vector with a four-vector is Lorentz covariant, up to the determinant of the
  Lorentz transformation.
- `lorentzAlgebra.val_pauliLubanski_lorentzGroup_smul` : the Pauli–Lubanski vector at a
  transformed four-momentum, in components: a pseudovector.
- `lorentzAlgebra.val_pauliLubanski_lorentzGroup_smul_of_isProper` : under proper Lorentz
  transformations it transforms as a four-vector.
- `lorentzAlgebra.pauliLubanski_lorentzGroup_smul_of_isProper` : the same, in the Lorentz
  algebra, with the generators moved by the adjoint action `lorentzAlgebra.adjointAction`.
- `lorentzAlgebra.mul_val_pauliLubanski_mul_inv` : the same covariance, solved for the
  conjugated components.
- `lorentzAlgebra.mul_val_pauliLubanski_mul_inv_of_smul_eq` : the little group of the
  four-momentum maps the components of the Pauli–Lubanski vector into combinations of each
  other.
- `lorentzAlgebra.lie_pauliLubanski` : the bracket of a Lorentz generator with the
  Pauli–Lubanski vector, the infinitesimal form of its covariance.
- `lorentzAlgebra.lie_pauliLubanski_of_mulVec_eq_zero` : a generator of the little group turns
  the components into combinations of each other.
- `lorentzAlgebra.lie_pauliLubanski_pauliLubanski` : the components close under the bracket.

## iii. Table of contents

- A. The Pauli–Lubanski vector
- B. Linearity in the four-momentum
- C. Generators of the little group
- D. The Pauli–Lubanski vector at rest
- E. The Pauli–Lubanski vector of a massless particle
- F. The massless little group generated by the Pauli–Lubanski vector
- G. Lorentz covariance
- H. Infinitesimal Lorentz covariance

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Pauli–Lubanski vector).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2 (the little groups of massive and massless momenta, and the generators
  of the massless little group as the Lie algebra of the Euclidean group).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Little group (the components in
  terms of rotation and boost generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Little_group>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Definition (the definition with the
  Levi-Civita symbol, and the commutators `[J_μν, W_ρ]` and `[W_μ, W_ν]` showing that it
  transforms as a vector and that its components close under the bracket).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, p. 197. For a positive mass the little group acts by an irreducible
  representation of the rotation group, which fixes the spin.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, pp. 197–198. When the translations of the Euclidean group act
  trivially, the massless representations are labelled by an integer or a half integer. The
  massless Dirac equation is given as an example.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public section

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

open Matrix

namespace lorentzAlgebra

open Lorentz.Vector

/-!

## A. The Pauli–Lubanski vector

-/

/-- The Pauli–Lubanski vector on states of a fixed four-momentum `p`, as Lorentz generators.
Its time component is `p⃗ · J⃗` and its spatial part is `p⁰ J⃗ - p⃗ × K⃗`, with `J_i` the rotation
generator `rotation i` and `K_i` the boost generator `boost i`. The cross product is written out
with the cyclic indices `i + 1` and `i + 2` modulo `3`. Its sign is the one for which every
component annihilates `p` (`pauliLubanski_mulVec_eq_zero`). -/
noncomputable def pauliLubanski (p : Lorentz.Vector 3) : Fin 1 ⊕ Fin 3 → lorentzAlgebra
  | Sum.inl _ => ∑ i, p (Sum.inr i) • rotation i
  | Sum.inr i => p (Sum.inl 0) • rotation i - p (Sum.inr (i + 1)) • boost (i + 2) +
      p (Sum.inr (i + 2)) • boost (i + 1)

/-- The time component of the Pauli–Lubanski vector is `p⃗ · J⃗`, the angular momentum along the
momentum. -/
lemma pauliLubanski_inl (p : Lorentz.Vector 3) (μ : Fin 1) :
    pauliLubanski p (Sum.inl μ) = ∑ i, p (Sum.inr i) • rotation i := rfl

/-- The spatial components of the Pauli–Lubanski vector are `p⁰ J⃗ - p⃗ × K⃗`. -/
lemma pauliLubanski_inr (p : Lorentz.Vector 3) (i : Fin 3) :
    pauliLubanski p (Sum.inr i) = p (Sum.inl 0) • rotation i -
      p (Sum.inr (i + 1)) • boost (i + 2) + p (Sum.inr (i + 2)) • boost (i + 1) := rfl

/-!

## B. Linearity in the four-momentum

-/

/-- The Pauli–Lubanski vector is additive in the four-momentum. -/
lemma pauliLubanski_add (p q : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (p + q) μ = pauliLubanski p μ + pauliLubanski q μ := by
  rcases μ with μ | i
  · simp only [pauliLubanski_inl, Lorentz.Vector.apply_add, _root_.add_smul, Finset.sum_add_distrib]
  · simp only [pauliLubanski_inr, Lorentz.Vector.apply_add, _root_.add_smul]
    abel

/-- Rescaling the four-momentum rescales the Pauli–Lubanski vector by the same factor. -/
lemma pauliLubanski_smul (a : ℝ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (a • p) μ = a • pauliLubanski p μ := by
  rcases μ with μ | i
  · simp only [pauliLubanski_inl, Lorentz.Vector.apply_smul, Finset.smul_sum, smul_smul]
  · simp only [pauliLubanski_inr, Lorentz.Vector.apply_smul]
    module

/-- The Pauli–Lubanski vector vanishes at zero four-momentum. -/
@[simp]
lemma pauliLubanski_zero (μ : Fin 1 ⊕ Fin 3) : pauliLubanski 0 μ = 0 := by
  rw [← zero_smul ℝ (0 : Lorentz.Vector 3), pauliLubanski_smul, zero_smul]

/-!

## C. Generators of the little group

-/

/-- Each component of the Pauli–Lubanski vector annihilates the four-momentum. So it is a generator
of the little group of the four-momentum. -/
lemma pauliLubanski_mulVec_eq_zero (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski p μ).1 *ᵥ p.val = 0 := by
  ext ν
  fin_cases μ <;> fin_cases ν <;>
    simp [pauliLubanski_inl, pauliLubanski_inr, mulVec, dotProduct, Fin.sum_univ_three,
      rotation_val, boost_val, rotationGenerator, boostGenerator] <;> ring

/-- The finite Lorentz transformation generated by a component of the Pauli–Lubanski vector, for
any value `t` of its parameter, leaves the four-momentum unchanged: it lies in the little group of
the four-momentum. -/
lemma exp_smul_pauliLubanski_mem_stabilizer (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) (t : ℝ) :
    (⟨⟨NormedSpace.exp (t • pauliLubanski p μ).1, exp_mem_lorentzGroup _⟩,
      exp_mem_restricted_lorentzGroup _⟩ : LorentzGroup.restricted 3) ∈
      MulAction.stabilizer (LorentzGroup.restricted 3) p :=
  exp_mem_stabilizer_of_mulVec_eq_zero _ <| by
    rw [SetLike.val_smul, Matrix.smul_mulVec, pauliLubanski_mulVec_eq_zero, _root_.smul_zero]

/-- The Pauli–Lubanski vector is orthogonal to the four-momentum in the Minkowski metric:
`p⁰ W⁰ - p⃗ · W⃗ = 0`. Here the diagonal entries of the Minkowski matrix supply the signs. -/
lemma sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero (p : Lorentz.Vector 3) :
    ∑ μ, (minkowskiMatrix μ μ * p μ) • pauliLubanski p μ = 0 := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, pauliLubanski_inl,
    pauliLubanski_inr, Fin.default_eq_zero, Fin.isValue]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  module

/-!

## D. The Pauli–Lubanski vector at rest

-/

variable {c : SpeedOfLight} {m E : ℝ}

/-- For a particle at rest the time component of the Pauli–Lubanski vector vanishes. -/
@[simp]
lemma pauliLubanski_restMomentum_inl (μ : Fin 1) :
    pauliLubanski (restMomentum c m) (Sum.inl μ) = 0 := by
  simp [pauliLubanski_inl, restMomentum_eq_smul_basis]

/-- For a particle at rest the spatial Pauli–Lubanski vector is the rotation generator times the
product of the mass and the speed of light: up to this factor it is the spin of the particle. -/
@[simp]
lemma pauliLubanski_restMomentum_inr (i : Fin 3) :
    pauliLubanski (restMomentum c m) (Sum.inr i) = (m * c.val) • rotation i := by
  simp [pauliLubanski_inr, restMomentum_eq_smul_basis]

/-- For a particle of mass `m` at rest the spatial components `W^i` of the Pauli–Lubanski vector
obey the rotation algebra, scaled by the product of the mass and the speed of light `c`:
`⁅W^i, W^{i + 1}⁆ = m c W^{i + 2}`, indices modulo `3`. -/
lemma lie_pauliLubanski_restMomentum (i : Fin 3) :
    ⁅pauliLubanski (restMomentum c m) (Sum.inr i),
      pauliLubanski (restMomentum c m) (Sum.inr (i + 1))⁆ =
      (m * c.val) • pauliLubanski (restMomentum c m) (Sum.inr (i + 2)) := by
  simp only [pauliLubanski_restMomentum_inr, smul_lie, lie_smul, lie_rotation_rotation, smul_smul]

open Lorentz.SL2C in
/-- For a particle of mass `m` at rest, the spatial component `W^i` of the Pauli–Lubanski vector
generates the spin rotations about the axis `i`. With `c` the speed of light, `exp(t W^i)` is the
rotation by the angle `t m c` about that axis. It is lifted by `Lorentz.SL2C.rotationAxis`, an
element of `SU(2)`. This is the massive counterpart of the massless exponentials in section F. -/
lemma exp_smul_pauliLubanski_restMomentum_inr (t : ℝ) (i : Fin 3) :
    NormedSpace.exp (t • pauliLubanski (restMomentum c m) (Sum.inr i)).1 =
      (toLorentzGroup (rotationAxis i (t * (m * c.val)))).1 := by
  rw [pauliLubanski_restMomentum_inr, smul_smul, toLorentzGroup_rotationAxis]

/-!

## E. The Pauli–Lubanski vector of a massless particle

-/

/-- For a massless particle of energy `E` moving along the `z` axis, the time component of the
Pauli–Lubanski vector is the energy divided by the speed of light `c`, times the generator of
rotations about the direction of motion. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inl (μ : Fin 1) :
    pauliLubanski (masslessMomentum c E 2) (Sum.inl μ) = (E / c.val) • rotation 2 := by
  simp [pauliLubanski_inl]

/-- For a massless particle moving along the `z` axis, the `z` component of the Pauli–Lubanski
vector equals its time component, just as for the four-momentum. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_two :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 2) = (E / c.val) • rotation 2 := by
  simp [pauliLubanski_inr, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]

/-- For a massless particle of energy `E` moving along the `z` axis, the `x` component of the
Pauli–Lubanski vector is `E / c` times `J₀ + K₁`, with `c` the speed of light. This generates null
rotations. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_zero :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) =
      (E / c.val) • (rotation 0 + boost 1) := by
  simp [pauliLubanski_inr, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]

/-- For a massless particle of energy `E` moving along the `z` axis, the `y` component of the
Pauli–Lubanski vector is `E / c` times `J₁ - K₀`, with `c` the speed of light. This is the other
generator of null rotations. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_one :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 1) =
      (E / c.val) • (rotation 1 - boost 0) := by
  simp [pauliLubanski_inr, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    _root_.smul_sub]

/-- For a massless particle moving along the `z` axis, the two transverse components of the
Pauli–Lubanski vector commute: null rotations commute with each other. -/
lemma lie_pauliLubanski_masslessMomentum_inr_zero_inr_one_eq_zero :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inr 0),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)⁆ = 0 := by
  rw [pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one]
  apply Subtype.ext
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotation_val, boost_val,
      rotationGenerator, boostGenerator]

/-- For a massless particle moving along the `z` axis, the time component of the Pauli–Lubanski
vector rotates the `x` component into the `y` component, with the factor `E / c` of the energy
over the speed of light. -/
lemma lie_pauliLubanski_masslessMomentum_inl_inr_zero (μ : Fin 1) :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inl μ),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)⁆ =
      (E / c.val) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1) := by
  rw [pauliLubanski_masslessMomentum_inl, pauliLubanski_masslessMomentum_inr_zero,
    pauliLubanski_masslessMomentum_inr_one]
  apply Subtype.ext
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotation_val, boost_val,
      rotationGenerator, boostGenerator]

/-- For a massless particle moving along the `z` axis, the time component of the Pauli–Lubanski
vector rotates the `y` component into minus the `x` component, with the factor `E / c` of the
energy over the speed of light. -/
lemma lie_pauliLubanski_masslessMomentum_inl_inr_one (μ : Fin 1) :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inl μ),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)⁆ =
      -((E / c.val) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)) := by
  rw [pauliLubanski_masslessMomentum_inl, pauliLubanski_masslessMomentum_inr_zero,
    pauliLubanski_masslessMomentum_inr_one]
  apply Subtype.ext
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotation_val, boost_val,
      rotationGenerator, boostGenerator]

/-!

## F. The massless little group generated by the Pauli–Lubanski vector

-/

open Lorentz.SL2C

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, the time component of
the Pauli–Lubanski vector generates the axial rotations. Write `W⁰` for it and `c` for the speed
of light. Then `exp(t W⁰)` is the rotation by the angle `t E / c` about the direction of motion.
It is lifted by the axial rotation of the phase `exp(i t E / (2 c))`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inl (hE : E ≠ 0) (t : ℝ) (μ : Fin 1) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inl μ)).1 =
      (toLorentzGroup (axialRotation c hE (Circle.exp (t * E / c.val / 2))).1).1 := by
  rw [toLorentzGroup_axialRotation_circleExp, pauliLubanski_masslessMomentum_inl, smul_smul,
    mul_div_assoc]

/-- For a massless particle moving along the `z` axis, every combination of the two transverse
components of the Pauli–Lubanski vector cubes to zero. So the exponential series of a generator
of null rotations stops after the quadratic term. -/
lemma val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero (a b : ℝ) :
    (a • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      b • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 ^ 3 = 0 := by
  rw [pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator,
      boostGenerator] <;> ring

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, the transverse
components of the Pauli–Lubanski vector generate the null rotations. Write `W_x` and `W_y` for
the `x` and `y` components, and `c` for the speed of light. The null rotation by the complex
number `z` lifts `exp((c / E) (-z.im W_x + z.re W_y))`. So the transverse Pauli–Lubanski
components generate the translations in the Euclidean group of the plane. -/
lemma exp_smul_add_smul_pauliLubanski_masslessMomentum (hE : E ≠ 0) (z : ℂ) :
    NormedSpace.exp ((c.val / E) • ((-z.im) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      z.re • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1))).1 =
      (toLorentzGroup (nullRotation c hE z).1).1 := by
  have hexp (A : lorentzAlgebra) (hA : A.1 ^ 3 = 0) :
      NormedSpace.exp A.1 = 1 + A.1 + (2⁻¹ : ℝ) • A.1 ^ 2 := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) A.1, tsum_eq_sum (s := Finset.range 3)]
    · simp [Finset.sum_range_succ, Nat.factorial]
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      rw [← Nat.add_sub_cancel' hn, pow_add, hA, zero_mul, _root_.smul_zero]
  have hc (x : ℝ) : c.val / E * x * (E / c.val) = x := by
    have := c.val_pos.ne'
    field_simp
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [_root_.smul_add, smul_smul, smul_smul,
    hexp _ (val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero _ _),
    pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one, smul_smul,
    smul_smul, hc, hc, toLorentzGroup_nullRotation]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator,
      boostGenerator, hz] <;> ring

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, write `W_x` for the
`x` component of the Pauli–Lubanski vector and `c` for the speed of light. Then `exp(t W_x)` is
lifted by the null rotation by the imaginary number `-i t E / c`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inr_zero (hE : E ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)).1 =
      (toLorentzGroup (nullRotation c hE (-((t * E / c.val : ℝ) : ℂ) * Complex.I)).1).1 := by
  have hre : (-((t * E / c.val : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  have him : (-((t * E / c.val : ℝ) : ℂ) * Complex.I).im = -(t * E / c.val) := by simp
  have ht : c.val / E * (t * E / c.val) = t := by
    have := c.val_pos.ne'
    field_simp
  rw [← exp_smul_add_smul_pauliLubanski_masslessMomentum hE, hre, him, neg_neg, zero_smul,
    add_zero, smul_smul, ht]

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, write `W_y` for the
`y` component of the Pauli–Lubanski vector and `c` for the speed of light. Then `exp(t W_y)` is
lifted by the null rotation by the real number `t E / c`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inr_one (hE : E ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 =
      (toLorentzGroup (nullRotation c hE ((t * E / c.val : ℝ) : ℂ)).1).1 := by
  have ht : c.val / E * (t * E / c.val) = t := by
    have := c.val_pos.ne'
    field_simp
  rw [← exp_smul_add_smul_pauliLubanski_masslessMomentum hE, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_smul, zero_add, smul_smul, ht]

/-!

## G. Lorentz covariance

-/

/-- The Pauli–Lubanski vector is the Levi-Civita symbol contracted with the four-momentum `p`.
Contract its components with a four-vector `u`, weighting the component `μ` by
`minkowskiMatrix μ μ * u μ`, which lowers the index of `u`. Apply the resulting Lorentz generator
to a four-vector `v`, and pair the result with a four-vector `w` in the Minkowski product. This
gives the determinant of the components of `u`, `p`, `w` and `v`, taken in this order. -/
lemma minkowskiProduct_sum_smul_pauliLubanski_mulVec (p u w v : Lorentz.Vector 3) :
    ⟪w, ⟨(∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *ᵥ v.val⟩⟫ₘ =
      Lorentz.Vector.basis.det (Sum.elim (fun _ : Fin 1 => u) ![p, w, v]) := by
  have h0 : finSumFinEquiv.symm (0 : Fin 4) = (Sum.inl 0 : Fin 1 ⊕ Fin 3) := rfl
  have h1 : finSumFinEquiv.symm (1 : Fin 4) = (Sum.inr 0 : Fin 1 ⊕ Fin 3) := rfl
  have h2 : finSumFinEquiv.symm (2 : Fin 4) = (Sum.inr 1 : Fin 1 ⊕ Fin 3) := rfl
  have h3 : finSumFinEquiv.symm (3 : Fin 4) = (Sum.inr 2 : Fin 1 ⊕ Fin 3) := rfl
  rw [Module.Basis.det_apply, ← Matrix.det_reindex_self finSumFinEquiv]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique]
  simp [minkowskiProduct_toCoord, Fintype.sum_sum_type, Fin.sum_univ_three, mulVec, dotProduct,
    pauliLubanski_inl, pauliLubanski_inr, rotation_val, boost_val, rotationGenerator,
    boostGenerator, Module.Basis.toMatrix_apply, basis_repr_apply, Fin.succAbove, h0, h1, h2, h3]
  ring

/-- The Pauli–Lubanski vector is Lorentz covariant. Contract it with a four-vector `u` as in
`minkowskiProduct_sum_smul_pauliLubanski_mulVec`. Transform both the four-momentum `p` and `u` by
a Lorentz transformation `Λ`. The contraction becomes the old one conjugated by `Λ`, times the
determinant of `Λ`. This determinant is `1` for proper transformations and `-1` for improper ones
such as parity. -/
lemma sum_smul_val_pauliLubanski_lorentzGroup_smul (Λ : LorentzGroup 3) (p u : Lorentz.Vector 3) :
    ∑ μ, (minkowskiMatrix μ μ * (Λ • u) μ) • (pauliLubanski (Λ • p) μ).1 =
      Λ.1.det • (Λ.1 * (∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *
        (Λ⁻¹).1) := by
  refine Matrix.ext_iff_mulVec.2 fun v => Lorentz.Vector.mk.inj <| sub_eq_zero.1 <|
    (minkowskiProduct_eq_zero_forall_iff _).1 fun w => ?_
  rw [minkowskiProduct_symm, map_sub, sub_eq_zero]
  have hfam : (Sum.elim (fun _ => Λ • u) ![Λ • p, w, ⟨v⟩] : Fin 1 ⊕ Fin 3 → Lorentz.Vector 3) =
      fun μ => Λ • Sum.elim (fun _ : Fin 1 => u) ![p, Λ⁻¹ • w, Λ⁻¹ • ⟨v⟩] μ := by
    funext μ
    rcases μ with μ | μ
    · rfl
    · fin_cases μ <;> simp
  have hv : (⟨(Λ.1.det • (Λ.1 * (∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *
      (Λ⁻¹).1)) *ᵥ v⟩ : Lorentz.Vector 3) = Λ.1.det • Λ •
      (⟨(∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *ᵥ
        (Λ⁻¹ • (⟨v⟩ : Lorentz.Vector 3)).val⟩ : Lorentz.Vector 3) := by
    rw [smul_eq_mulVec, smul_eq_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  rw [minkowskiProduct_sum_smul_pauliLubanski_mulVec, hfam, basis_det_lorentzGroup_smul,
    ← minkowskiProduct_sum_smul_pauliLubanski_mulVec, hv, map_smul (minkowskiProduct w),
    smul_eq_mul, ← minkowskiProduct_invariant (Λ⁻¹ • w) _ Λ, smul_inv_smul]

/-- The Pauli–Lubanski vector at a transformed four-momentum, in components. Let `Λ` be a
Lorentz transformation, and write `W^ν(p)` for `pauliLubanski p ν`. Then `W^μ(Λ • p)` is the
determinant of `Λ` times the sum over `ν` of the matrix entry `Λ.1 μ ν` times `Λ W^ν(p) Λ⁻¹`.
So `W` transforms like the four-momentum, with the generators conjugated by `Λ`. The extra sign
for improper transformations makes it a pseudovector. -/
lemma val_pauliLubanski_lorentzGroup_smul (Λ : LorentzGroup 3) (p : Lorentz.Vector 3)
    (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski (Λ • p) μ).1 =
      Λ.1.det • ∑ ν, Λ.1 μ ν • (Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1) := by
  have hc (ν : Fin 1 ⊕ Fin 3) : minkowskiMatrix ν ν * (Λ⁻¹ • Lorentz.Vector.basis μ) ν =
      minkowskiMatrix μ μ * Λ.1 μ ν := by
    rw [smul_eq_sum, LorentzGroup.inv_eq_dual]
    simp only [Lorentz.Vector.basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, minkowskiMatrix.dual_apply]
    rw [← mul_assoc, ← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul, mul_comm]
  have h := sum_smul_val_pauliLubanski_lorentzGroup_smul Λ p (Λ⁻¹ • Lorentz.Vector.basis μ)
  simp only [smul_inv_smul, Lorentz.Vector.basis_apply, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc, ← smul_smul, ← Finset.smul_sum,
    Matrix.mul_smul, Matrix.smul_mul, smul_comm _ (minkowskiMatrix μ μ)] at h
  rw [smul_right_injective _ minkowskiMatrix.η_diag_ne_zero h]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Under a proper Lorentz transformation `Λ`, such as an element of the restricted Lorentz
group, the Pauli–Lubanski vector transforms as a four-vector. Write `W^ν(p)` for
`pauliLubanski p ν`. Then `W^μ(Λ • p)` is the sum over `ν` of the matrix entry `Λ.1 μ ν` times
`Λ W^ν(p) Λ⁻¹`. -/
lemma val_pauliLubanski_lorentzGroup_smul_of_isProper (Λ : LorentzGroup 3)
    (hΛ : LorentzGroup.IsProper Λ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski (Λ • p) μ).1 = ∑ ν, Λ.1 μ ν • (Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1) := by
  rw [val_pauliLubanski_lorentzGroup_smul, hΛ, one_smul]

/-- Under a proper Lorentz transformation `Λ` the Pauli–Lubanski vector transforms as a
four-vector, stated in the Lorentz algebra. Write `W^ν(p)` for `pauliLubanski p ν`. Then
`W^μ(Λ • p)` is the sum over `ν` of the matrix entry `Λ.1 μ ν` times the adjoint action of `Λ`
on `W^ν(p)`. -/
lemma pauliLubanski_lorentzGroup_smul_of_isProper (Λ : LorentzGroup 3)
    (hΛ : LorentzGroup.IsProper Λ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (Λ • p) μ = ∑ ν, Λ.1 μ ν • adjointAction Λ (pauliLubanski p ν) := by
  refine Subtype.ext ?_
  rw [val_pauliLubanski_lorentzGroup_smul_of_isProper Λ hΛ]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coe_adjointAction_apply]

/-- The inverse form of the covariance of the Pauli–Lubanski vector. Let `Λ` be a Lorentz
transformation, and write `W^μ(p)` for `pauliLubanski p μ`. Conjugating `W^ν(p)` by `Λ` gives the
determinant of `Λ` times the sum over `μ` of the matrix entry `(Λ⁻¹).1 ν μ` times `W^μ(Λ • p)`.
For proper `Λ` this is the usual transformation law of a vector operator. -/
lemma mul_val_pauliLubanski_mul_inv (Λ : LorentzGroup 3) (p : Lorentz.Vector 3)
    (ν : Fin 1 ⊕ Fin 3) :
    Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1 =
      Λ.1.det • ∑ μ, (Λ⁻¹).1 ν μ • (pauliLubanski (Λ • p) μ).1 := by
  have hdet : (Λ⁻¹).1.det = Λ.1.det := by
    rw [LorentzGroup.inv_eq_dual]
    exact minkowskiMatrix.det_dual _
  have h1 : Λ.1 * (Λ⁻¹).1 = 1 := by
    rw [LorentzGroup.coe_inv, LorentzGroup.subtype_mul_inv]
  conv_lhs => rw [← inv_smul_smul Λ p, val_pauliLubanski_lorentzGroup_smul, inv_inv, hdet]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, ← mul_assoc, h1,
    one_mul]
  simp only [mul_assoc, h1, mul_one]

/-- The little group of a four-momentum `p` maps the components of the Pauli–Lubanski vector at
`p` into combinations of each other. Let `Λ` be a Lorentz transformation that leaves `p`
unchanged, and write `W^μ(p)` for `pauliLubanski p μ`. Conjugating `W^ν(p)` by `Λ` gives the
determinant of `Λ` times the sum over `μ` of the matrix entry `(Λ⁻¹).1 ν μ` times `W^μ(p)`. So the
components of the Pauli–Lubanski vector at `p` span a space of generators that the little group
maps to itself. -/
lemma mul_val_pauliLubanski_mul_inv_of_smul_eq (Λ : LorentzGroup 3) {p : Lorentz.Vector 3}
    (hΛ : Λ • p = p) (ν : Fin 1 ⊕ Fin 3) :
    Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1 =
      Λ.1.det • ∑ μ, (Λ⁻¹).1 ν μ • (pauliLubanski p μ).1 := by
  rw [mul_val_pauliLubanski_mul_inv, hΛ]

/-!

## H. Infinitesimal Lorentz covariance

-/

/-- The Pauli–Lubanski vector is Lorentz covariant at the level of the Lie algebra. Let `X` be a
Lorentz generator, and write `W^ν(p)` for `pauliLubanski p ν`. Write `X p` for the four-vector
`⟨X.1 *ᵥ p.val⟩`, the change of `p` under `X`. The bracket of `X` with `W^ν(p)` is `W^ν(X p)`,
minus the sum over `μ` of the matrix entry `X.1 ν μ` times `W^μ(p)`. The first term comes from
the change of the four-momentum. The second acts on the index of `W`, as for any four-vector.
This is the infinitesimal form of `pauliLubanski_lorentzGroup_smul_of_isProper`. -/
lemma lie_pauliLubanski (X : lorentzAlgebra) (p : Lorentz.Vector 3) (ν : Fin 1 ⊕ Fin 3) :
    ⁅X, pauliLubanski p ν⁆ =
      pauliLubanski ⟨X.1 *ᵥ p.val⟩ ν - ∑ μ, X.1 ν μ • pauliLubanski p μ := by
  have hX01 := space_comps X 0 1
  have hX12 := space_comps X 1 2
  have hX20 := space_comps X 2 0
  refine eq_of_boostCoordinates_eq_of_rotationCoordinates_eq ?_ ?_
  all_goals
    simp only [boostCoordinates_lie, rotationCoordinates_lie]
    ext j
    fin_cases ν <;> fin_cases j <;>
    simp only [pauliLubanski_inl, pauliLubanski_inr, map_sub, map_add, map_smul, map_sum,
      boostCoordinates_boost, rotationCoordinates_boost, boostCoordinates_rotation,
      rotationCoordinates_rotation, Fintype.sum_sum_type, Fin.sum_univ_three] <;>
    simp [boostCoordinates_apply, rotationCoordinates_apply, basis_repr_boost, basis_repr_rotation,
      cross_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, diag_comp,
      time_comps, hX01, hX12, hX20] <;> ring

/-- A generator `X` of the little group of the four-momentum `p` turns the components of the
Pauli–Lubanski vector at `p` into combinations of each other. Write `W^ν` for `pauliLubanski p ν`.
Since `X` annihilates `p`, the bracket of `X` with `W^ν` is minus the sum over `μ` of the matrix
entry `X.1 ν μ` times `W^μ`. This is the infinitesimal form of
`mul_val_pauliLubanski_mul_inv_of_smul_eq`. -/
lemma lie_pauliLubanski_of_mulVec_eq_zero {X : lorentzAlgebra} {p : Lorentz.Vector 3}
    (h : X.1 *ᵥ p.val = 0) (ν : Fin 1 ⊕ Fin 3) :
    ⁅X, pauliLubanski p ν⁆ = -∑ μ, X.1 ν μ • pauliLubanski p μ := by
  rw [lie_pauliLubanski, (val_eq_zero_iff ⟨X.1 *ᵥ p.val⟩).1 h, pauliLubanski_zero, zero_sub]

/-- The components of the Pauli–Lubanski vector at a fixed four-momentum `p` close under the
bracket. Write `W^μ` for `pauliLubanski p μ`. The bracket of `W^μ` with `W^ν` is minus the sum
over `σ` of the matrix entry `(W^μ).1 ν σ` times `W^σ`. So the components span a Lie algebra of
generators of the little group of `p`. At rest it is the rotation algebra
(`lie_pauliLubanski_restMomentum`), and for a massless four-momentum the algebra of the Euclidean
group of the plane. -/
lemma lie_pauliLubanski_pauliLubanski (p : Lorentz.Vector 3) (μ ν : Fin 1 ⊕ Fin 3) :
    ⁅pauliLubanski p μ, pauliLubanski p ν⁆ =
      -∑ σ, (pauliLubanski p μ).1 ν σ • pauliLubanski p σ :=
  lie_pauliLubanski_of_mulVec_eq_zero (pauliLubanski_mulVec_eq_zero p μ) ν

end lorentzAlgebra
