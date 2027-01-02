/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Orthochronous.Basic
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
public import PhyslibFrontier.Relativity.Poincare.ParityWignerElement
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Velocity.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
/-!

# The standard boost of a massive particle

## i. Overview

Wigner's one-particle states of a massive particle are built from the states at rest. For each
four-momentum `p` on the positive-energy mass shell one needs a Lorentz transformation that takes
the rest momentum `q = (m c, 0)` to `p`. The usual choice is the pure boost from rest to `p`, the
standard boost. In this module we give it explicitly in the double cover `SL(2, ℂ)`, as a choice
of standard Lorentz transformations `Lorentz.ISL2C.standardBoost`.

Write `P` for the Hermitian matrix `p⁰ - p⃗·σ⃗` of a four-momentum `p`. In Lean this is
`Lorentz.Vector.toHermitianMatrix p`, on which `SL(2, ℂ)` acts by `P ↦ A P Aᴴ`
(`Lorentz.SL2C.mul_toHermitianMatrix_mul_conjTranspose`). The rest momentum has the matrix
`m c` times the identity. A matrix `B` with `B (m c) Bᴴ = P` therefore takes the rest momentum to
`p`. The standard boost is the positive square root `B = √(P / (m c))`. For a two by two matrix
the square root is explicit:

  `B = (P + m c) / √⟪p + q, p + q⟫ₘ`, with `⟪p + q, p + q⟫ₘ = 2 m c (p⁰ + m c)`.

The numerator is the matrix of the four-vector `p + q`. The denominator makes the determinant
one. That `B` squares to `P / (m c)` is
`Lorentz.Vector.inv_sqrt_smul_toHermitianMatrix_add_restMomentum_mul_self`. Off the mass shell
the standard boost is the identity, a value that plays no role.

A unitary `SL(2, ℂ)` matrix is a rotation, and a Hermitian one is a boost. The standard boost is
Hermitian, so it is a pure boost. At rest it is the identity. Conjugating it by a rotation `R`, an
element of the lifted little group `SU(2)`, gives the standard boost at the rotated momentum. So
the Wigner element of a rotation is the rotation itself, at every momentum. Under rotations, the
spin of a moving massive particle turns exactly as at rest.

The inverse of the standard boost, the boost from `p` back to rest, is the adjugate
`(P̄ + m c) / √⟪p + q, p + q⟫ₘ`. Here `P̄` is the matrix `p⁰ + p⃗·σ⃗` of `p`, in Lean
`∑ μ, p μ • σ μ`. The inverse is a Hermitian square root of `P̄ / (m c)`. An `SL(2, ℂ)` matrix
acts on the left-handed component of a Dirac spinor by itself. It acts on the dual right-handed
component by the inverse of its conjugate transpose. So the standard boost acts on the two
components by these two square roots.

Parity, `LorentzGroup.parity`, reverses the spatial momentum `p⃗` and fixes the rest momentum. So it
turns the matrix `P + m c` of `p + q` into `P̄ + m c`. The standard boost at the parity-reflected
four-momentum is therefore the inverse of the standard boost at `p`. A mirror turns the boost from
rest to `p` into the boost from `p` back to rest. In other words, it is the parity conjugate
`Lorentz.SL2C.parityConjugation`, the map `A ↦ (A⁻¹)ᴴ` which lifts the conjugation of Lorentz
transformations by parity. So a Poincaré transformation and its reflection by parity have the same
Wigner elements, at four-momenta related by parity. This is why parity and time reversal act on the
one-particle states without a Wigner rotation. The standard boost at the reflected four-momentum
also carries each spatial basis vector to minus the parity reflection of its image under the
standard boost at `p`.

The standard boost depends continuously on the four-momentum on the positive-energy mass shell.
This shell is a measurable set. Off the shell the standard boost is the identity. So it is a
measurable function of the four-momentum, as needed to integrate wave functions over the massive
orbit.

The massive orbit is the positive-energy mass shell, so the standard boost is continuous along the
whole orbit. This makes the one-particle representations built on it strongly continuous.

The Lorentz transformation of the standard boost is the familiar pure boost matrix. Write `p⁰` for
the time component of `p` and `p^i` for its spatial component `p (Sum.inr i)`. The time-time
entry is `p⁰ / (m c)`, the Lorentz factor of the moving particle. Its other entries in the time
row and the time column are `p^i / (m c)`. Its spatial block is the identity plus
`p^i p^j / (m c (p⁰ + m c))`. So it is a symmetric matrix. It is Physlib's
`LorentzGroup.generalizedBoost` from the four-velocity at rest to the four-velocity `p / (m c)`.
The proof uses the identity `V(a) adj(V(x)) V(a) = V(2 ⟪a, x⟫ₘ a - ⟪a, a⟫ₘ x)` for the matrices
`V` of four-vectors, `Lorentz.Vector.toHermitianMatrix_mul_adjugate_mul_toHermitianMatrix`.

## ii. Key results

- `Lorentz.ISL2C.standardBoost` : the standard boost from rest, as standard Lorentz
  transformations of the massive orbit.
- `Lorentz.ISL2C.coe_standardBoost` : its matrix on the positive-energy mass shell.
- `Lorentz.ISL2C.conjTranspose_standardBoost` : it is Hermitian, so it is a pure boost.
- `Lorentz.ISL2C.coe_standardBoost_mul_self` : it is a square root of `P / (m c)`.
- `Lorentz.ISL2C.coe_standardBoost_inv` : the matrix of its inverse.
- `Lorentz.ISL2C.coe_standardBoost_inv_mul_self` : its inverse is a square root of `P̄ / (m c)`.
- `Lorentz.ISL2C.star_coe_standardBoost_mulVec_dotProduct_coe_standardBoost_inv_mulVec` : the
  overlap of two spinors, one boosted by it and the other by its inverse, is their overlap at rest.
- `Lorentz.ISL2C.standardBoost_restMomentum` : at rest it is the identity.
- `Lorentz.ISL2C.mul_standardBoost_mul_inv` : rotations conjugate it into the standard boost at
  the rotated momentum.
- `Lorentz.ISL2C.wignerElement_standardBoost` : the Wigner element of a rotation is the rotation
  itself.
- `Lorentz.ISL2C.inducedRepresentation_standardBoost_ofSL2C_apply_of_mem` : in the induced
  representation, a rotation turns the spin of a moving particle as that of the particle at rest.
- `Lorentz.ISL2C.continuousOn_coe_standardBoost` : it is continuous on the positive-energy mass
  shell.
- `Lorentz.ISL2C.continuousAt_coe_standardBoost` : it is continuous along the massive orbit.
- `Lorentz.ISL2C.measurable_coe_standardBoost` : it is measurable.
- `Lorentz.ISL2C.standardBoost_parity_smul` : at the parity-reflected four-momentum it is the
  inverse of the standard boost.
- `Lorentz.ISL2C.standardBoost_parity_smul_eq_parityConjugation` : at the parity-reflected
  four-momentum it is the parity conjugate of the standard boost.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost_parity_smul_smul_basis_inr` : at the
  parity-reflected four-momentum it carries each spatial basis vector to minus the parity
  reflection of its old image.
- `Lorentz.ISL2C.wignerElement_standardBoost_parity_smul` : a Poincaré transformation reflected by
  parity has the same Wigner elements at the reflected four-momenta.
- `Lorentz.ISL2C.parityWignerElement_standardBoost` : with the standard boosts, and the identity
  as the `SL(2, ℂ)` matrix taking the rest momentum to its parity transform, the Wigner element of
  parity is the identity.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost_smul` : the action of its Lorentz transformation on
  a four-vector.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost` : its Lorentz transformation is Physlib's
  generalized boost from rest to the moving four-velocity.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost_val_inl_inl` : its time-time entry is the Lorentz
  factor `p⁰ / (m c)`.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost_val_inr_inl` : its time column below the time-time
  entry is `p^i / (m c)`.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost_val_inl_inr` : its time row after the time-time
  entry is `p^j / (m c)`.
- `Lorentz.ISL2C.toLorentzGroup_standardBoost_val_inr_inr` : its spatial block is the identity plus
  `p^i p^j / (m c (p⁰ + m c))`.
- `Lorentz.ISL2C.transpose_toLorentzGroup_standardBoost_val` : its Lorentz transformation is a
  symmetric matrix.

## iii. Table of contents

- A. The standard boost
- B. The standard boost is a pure boost and a square root
- C. Wigner elements of rotations
- D. Continuity and measurability
- E. Parity
- F. The Lorentz transformation of the standard boost

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (10), the standard Lorentz transformations.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* Steane, An introduction to spinors, section III, equation (41), a boost of a spinor as the
  Hermitian matrix `cosh(ρ/2) - sinh(ρ/2) n⃗·σ⃗`.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E41>. [ref: steane2013_spinors]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.5, the standard boosts of a massive
  particle and the Wigner rotation, which for a rotation is the rotation itself.
  [ref: weinberg1995_qft1]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 2, equation (19), the
  matrix of the rotationless boost from rest to a four-momentum.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S2.E19>. [ref: polyzou2012_spin]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. For every momentum on the orbit, a matrix of determinant
  one is chosen whose Lorentz transformation brings the reference momentum into that momentum.
  Wigner writes this matrix `a(p)`.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup PauliMatrix Matrix
open scoped Lorentz.Vector

/-!

## A. The standard boost

-/

open Classical in
/-- The standard boost of a particle of positive mass `m`, with `c` the speed of light. Let `q` be
the rest momentum and `p` a four-momentum on the positive-energy mass shell. Write `X` for the
matrix `Vector.toHermitianMatrix (p + q)` of `p + q`. The standard boost at `p` is the
`SL(2, ℂ)` matrix `X / √⟪p + q, p + q⟫ₘ`. Since `X` is the matrix of `p` plus `m c` times the
identity, this is the pure boost from rest to `p`. Off the mass shell it is the identity. -/
noncomputable def standardBoost (c : SpeedOfLight) {m : ℝ} (hm : 0 < m) :
    StandardLorentzTransformation (Vector.restMomentum c m : Vector 3) where
  toFun p := if hp : p ∈ Vector.massShell c m then
      .mk (((√⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹ •
        Vector.toHermitianMatrix (p + Vector.restMomentum c m))
        (Vector.det_inv_sqrt_smul_toHermitianMatrix
          (Vector.minkowskiProduct_add_restMomentum_self_pos hm hp))
    else 1
  smul_eq p hp := by
    rw [← Vector.massShell_eq_orbit_restMomentum hm] at hp
    simp only [hp, ↓reduceDIte]
    rw [Subgroup.smul_def, coe_toRestrictedLorentzGroup]
    refine Vector.toHermitianMatrix_injective ?_
    rw [← mul_toHermitianMatrix_mul_conjTranspose, Vector.toHermitianMatrix_restMomentum,
      SpecialLinearGroup.coe_mk, conjTranspose_smul, (Vector.isHermitian_toHermitianMatrix _).eq,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul _ (m * c.val), mul_one,
      smul_mul_assoc (m * c.val),
      Vector.inv_sqrt_smul_toHermitianMatrix_add_restMomentum_mul_self hm hp, smul_smul,
      mul_inv_cancel₀ (mul_pos hm c.pos).ne', one_smul]

variable {c : SpeedOfLight} {m : ℝ} (hm : 0 < m) {p : Vector 3}

/-- Let `q` be the rest momentum and `p` a four-momentum on the positive-energy mass shell. The
matrix of the standard boost at `p` is `X / √⟪p + q, p + q⟫ₘ`. Here `X` is the matrix
`Vector.toHermitianMatrix (p + q)` of the four-vector `p + q`. -/
lemma coe_standardBoost (hp : p ∈ Vector.massShell c m) :
    (standardBoost c hm p).1 =
      (((√⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹ •
        Vector.toHermitianMatrix (p + Vector.restMomentum c m)) := by
  simp only [standardBoost, hp, ↓reduceDIte, SpecialLinearGroup.coe_mk]

/-- Off the positive-energy mass shell, the standard boost is the identity. -/
lemma standardBoost_of_notMem (hp : p ∉ Vector.massShell c m) : standardBoost c hm p = 1 := by
  simp only [standardBoost, hp, ↓reduceDIte]

/-!

## B. The standard boost is a pure boost and a square root

-/

/-- The matrix of the standard boost is Hermitian. A Hermitian `SL(2, ℂ)` matrix is a pure boost.
A unitary one is a rotation. So the standard boost contains no rotation. -/
lemma conjTranspose_standardBoost (p : Vector 3) :
    (standardBoost c hm p).1ᴴ = (standardBoost c hm p).1 := by
  by_cases hp : p ∈ Vector.massShell c m
  · rw [coe_standardBoost hm hp, conjTranspose_smul, (Vector.isHermitian_toHermitianMatrix _).eq,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · rw [standardBoost_of_notMem hm hp, SpecialLinearGroup.coe_one, conjTranspose_one]

/-- The inverse of the standard boost at a four-momentum `p` is Hermitian too. It is the pure
boost from `p` back to the rest momentum. -/
lemma conjTranspose_coe_standardBoost_inv (p : Vector 3) :
    ((standardBoost c hm p)⁻¹).1ᴴ = ((standardBoost c hm p)⁻¹).1 := by
  rw [← inverse_coe, conjTranspose_nonsing_inv, conjTranspose_standardBoost]

/-- The standard boost `B` at a four-momentum `p` is Hermitian. So the overlap `(B ξ)†(B⁻¹ η)` of
two two-component spinors `ξ` and `η` is the overlap `ξ†η`, without the boost. -/
lemma star_coe_standardBoost_mulVec_dotProduct_coe_standardBoost_inv_mulVec (p : Vector 3)
    (ξ η : Fin 2 → ℂ) :
    star ((standardBoost c hm p).1 *ᵥ ξ) ⬝ᵥ (((standardBoost c hm p)⁻¹).1 *ᵥ η) = star ξ ⬝ᵥ η := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_standardBoost,
    ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, one_mulVec]

/-- The inverse `B⁻¹` of the standard boost at a four-momentum `p` is Hermitian. So the overlap
`(B⁻¹ ξ)†(B η)` of two two-component spinors `ξ` and `η` is the overlap `ξ†η`, without the
boost. -/
lemma star_coe_standardBoost_inv_mulVec_dotProduct_coe_standardBoost_mulVec (p : Vector 3)
    (ξ η : Fin 2 → ℂ) :
    star (((standardBoost c hm p)⁻¹).1 *ᵥ ξ) ⬝ᵥ ((standardBoost c hm p).1 *ᵥ η) = star ξ ⬝ᵥ η := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_coe_standardBoost_inv,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mulVec]

/-- Let `p` be a four-momentum on the positive-energy mass shell. Write `P` for its matrix
`Vector.toHermitianMatrix p`. The matrix of the standard boost at `p` squares to `P / (m c)`,
with `m` the mass and `c` the speed of light. So it is a Hermitian square root of `P / (m c)`. -/
lemma coe_standardBoost_mul_self (hp : p ∈ Vector.massShell c m) :
    (standardBoost c hm p).1 * (standardBoost c hm p).1 =
      (m * c.val)⁻¹ • Vector.toHermitianMatrix p := by
  rw [coe_standardBoost hm hp,
    Vector.inv_sqrt_smul_toHermitianMatrix_add_restMomentum_mul_self hm hp]

/-- Let `q` be the rest momentum and `p` a four-momentum on the positive-energy mass shell. The
matrix of the inverse of the standard boost at `p` is `X̄ / √⟪p + q, p + q⟫ₘ`. Here `X̄` is the
matrix `∑ μ, (p + q) μ • σ μ` of the four-vector `p + q` with the Pauli matrices `σ μ`, that is
`(p + q)⁰ + (p⃗ + q⃗)·σ⃗`. It is the adjugate of the matrix of the standard boost. -/
lemma coe_standardBoost_inv (hp : p ∈ Vector.massShell c m) :
    ((standardBoost c hm p)⁻¹).1 =
      (((√⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹ •
        ∑ μ, (p + Vector.restMomentum c m : Vector 3) μ • σ μ) := by
  rw [SpecialLinearGroup.coe_inv, coe_standardBoost hm hp, adjugate_smul, Fintype.card_fin,
    pow_one, Vector.adjugate_toHermitianMatrix]

/-- Let `p` be a four-momentum on the positive-energy mass shell. Write `P̄` for the matrix
`∑ μ, p μ • σ μ` of `p` with the Pauli matrices `σ μ`, that is `p⁰ + p⃗·σ⃗`. The matrix of the
inverse of the standard boost at `p` squares to `P̄ / (m c)`, with `m` the mass and `c` the speed
of light. So it is a Hermitian square root of `P̄ / (m c)`. -/
lemma coe_standardBoost_inv_mul_self (hp : p ∈ Vector.massShell c m) :
    ((standardBoost c hm p)⁻¹).1 * ((standardBoost c hm p)⁻¹).1 =
      (m * c.val)⁻¹ • ∑ μ, p μ • σ μ := by
  rw [SpecialLinearGroup.coe_inv, ← adjugate_mul_distrib, coe_standardBoost_mul_self hm hp,
    ← Complex.coe_smul, adjugate_smul, Fintype.card_fin, pow_one,
    Vector.adjugate_toHermitianMatrix, Complex.coe_smul]

/-- A particle at rest needs no boost: the standard boost at the rest momentum is the
identity. -/
@[simp]
lemma standardBoost_restMomentum :
    standardBoost c hm (Vector.restMomentum c m) = 1 := by
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  refine Subtype.ext ?_
  rw [coe_standardBoost hm (Vector.restMomentum_mem_massShell hm), ← two_smul ℝ,
    Vector.minkowskiProduct_smul_self, Vector.minkowskiProduct_self_eq_of_mem_massShell
      (Vector.restMomentum_mem_massShell hm), ← mul_pow, Real.sqrt_sq (by positivity), map_smul,
    Vector.toHermitianMatrix_restMomentum, SpecialLinearGroup.coe_one]
  match_scalars
  field_simp
  rfl

/-!

## C. Wigner elements of rotations

-/

/-- Let `R` be a rotation, an element of the lifted little group `SU(2)` of the rest momentum.
Let `p` be a four-momentum on the positive-energy mass shell. Then `R * L p * R⁻¹`, with `L p` the
standard boost at `p`, is the standard boost at the rotated momentum `toLorentzGroup R • p`. -/
lemma mul_standardBoost_mul_inv {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (restricted 3) (Vector.restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (hp : p ∈ Vector.massShell c m) :
    R * standardBoost c hm p * R⁻¹ = standardBoost c hm (toLorentzGroup R • p) := by
  have hU := Matrix.mem_unitaryGroup_iff.mp
    ((Vector.mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR).1
  have hinv : (R⁻¹).1 = R.1ᴴ := by
    rw [← inverse_coe, Matrix.inv_eq_right_inv hU, star_eq_conjTranspose]
  have hq := toLorentzGroup_smul_eq_of_mem_comap_stabilizer hR
  have hRp : toLorentzGroup R • p ∈ Vector.massShell c m :=
    Vector.lorentzGroup_smul_mem_massShell (toLorentzGroup_isOrthochronous R) hp
  refine Subtype.ext ?_
  rw [coe_standardBoost hm hRp, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hinv,
    coe_standardBoost hm hp]
  conv_rhs => rw [← hq, ← smul_add, Vector.minkowskiProduct_invariant,
    ← mul_toHermitianMatrix_mul_conjTranspose]
  rw [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- Let `g` be a Poincaré transformation whose Lorentz part is a rotation. Take the standard boosts
as the standard transformations. Then the Wigner element of `g` at every four-momentum `p` on the
positive-energy mass shell is that rotation. So, under rotations, the spin of a moving massive
particle turns exactly as the spin of the particle at rest. -/
lemma wignerElement_standardBoost {g : ISL2C}
    (hg : g.lorentz ∈ (MulAction.stabilizer (restricted 3)
      (Vector.restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (hp : p ∈ Vector.massShell c m) :
    wignerElement (standardBoost c hm) g p = g.lorentz := by
  have h := lorentz_eq_mul_wignerElement (standardBoost c hm) g p
  rw [momentumAction_smul, Subgroup.smul_def, coe_toRestrictedLorentzGroup,
    ← mul_standardBoost_mul_inv hm hg hp] at h
  calc wignerElement (standardBoost c hm) g p
      = (g.lorentz * standardBoost c hm p * g.lorentz⁻¹)⁻¹ *
        (g.lorentz * standardBoost c hm p * g.lorentz⁻¹ * wignerElement (standardBoost c hm) g p *
          (standardBoost c hm p)⁻¹) * standardBoost c hm p := by group
    _ = g.lorentz := by
      rw [← h]
      group

/-- Under a rotation `R`, a massive particle's spin state at the momentum
`toRestrictedLorentzGroup R⁻¹ • k` moves to the momentum `k` and is turned by the spin
representation `D` of `R` itself, as at rest. -/
lemma inducedRepresentation_standardBoost_ofSL2C_apply_of_mem {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ℏ : ℝ)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (Vector.restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) V) {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (restricted 3) (Vector.restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup)
    (ψ : MulAction.orbit (restricted 3) (Vector.restMomentum c m : Vector 3) → V)
    (k : MulAction.orbit (restricted 3) (Vector.restMomentum c m : Vector 3)) :
    inducedRepresentation ℏ (standardBoost c hm) D (ofSL2C R) ψ k =
      D ⟨R, hR⟩ (ψ (toRestrictedLorentzGroup R⁻¹ • k)) := by
  have hp : ((toRestrictedLorentzGroup R⁻¹ • k : MulAction.orbit (restricted 3)
      (Vector.restMomentum c m : Vector 3)) : Vector 3) ∈ Vector.massShell c m := by
    rw [Vector.massShell_eq_orbit_restMomentum hm]
    exact (toRestrictedLorentzGroup R⁻¹ • k).2
  have hW := wignerElement_standardBoost hm (g := ofSL2C R) (by rwa [lorentz_ofSL2C]) hp
  rw [lorentz_ofSL2C] at hW
  rw [inducedRepresentation_ofSL2C_apply]
  exact congrArg (fun A => D A (ψ (toRestrictedLorentzGroup R⁻¹ • k))) (Subtype.ext hW)

/-!

## D. Continuity and measurability

-/

/-- The matrix of the standard boost depends continuously on the four-momentum `p` on the
positive-energy mass shell. Nearby momenta have nearby boosts from rest. -/
lemma continuousOn_coe_standardBoost :
    ContinuousOn (fun p => (standardBoost c hm p).1) (Vector.massShell c m) := by
  have hq : Continuous fun p : Vector 3 => p + Vector.restMomentum c m :=
    continuous_id.add continuous_const
  have hs : Continuous fun p : Vector 3 =>
      ((√⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Vector.minkowskiProduct.continuous₂.comp (hq.prodMk hq)).sqrt
  have hs0 : ∀ p ∈ (Vector.massShell c m : Set (Vector 3)),
      ((√⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ : ℝ) : ℂ) ≠ 0 :=
    fun p hp => Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Vector.minkowskiProduct_add_restMomentum_self_pos hm hp)).ne'
  have hX : Continuous fun p : Vector 3 => Vector.toHermitianMatrix (p + Vector.restMomentum c m) :=
    (LinearMap.continuous_of_finiteDimensional Vector.toHermitianMatrix).comp hq
  exact ((hs.continuousOn.inv₀ hs0).smul hX.continuousOn).congr fun p hp => coe_standardBoost hm hp

/-- Along the orbit of the rest momentum, the matrix of the standard boost depends continuously on
the four-momentum at every four-momentum `k` of the orbit. -/
lemma continuousAt_coe_standardBoost
    (k : MulAction.orbit (restricted 3) (Vector.restMomentum c m)) :
    ContinuousAt (fun p : MulAction.orbit (restricted 3) (Vector.restMomentum c m) =>
      (standardBoost c hm p.1).1) k :=
  ((continuousOn_coe_standardBoost hm).comp_continuous continuous_subtypeVal fun p => by
    rw [Vector.massShell_eq_orbit_restMomentum hm]
    exact p.2).continuousAt

/-- The matrix of the standard boost is a measurable function of the four-momentum. This is
needed to integrate wave functions built with it over the massive orbit. It is continuous on the
measurable positive-energy mass shell and constant off it. -/
lemma measurable_coe_standardBoost : Measurable fun p => (standardBoost c hm p).1 := by
  classical
  have h : (fun p => (standardBoost c hm p).1) =
      (Vector.massShell c m).piecewise (fun p => (standardBoost c hm p).1) fun _ => 1 := by
    funext p
    by_cases hp : p ∈ Vector.massShell c m
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp, standardBoost_of_notMem hm hp,
        SpecialLinearGroup.coe_one]
  rw [h]
  exact (continuousOn_coe_standardBoost hm).measurable_piecewise continuousOn_const
    Vector.measurableSet_massShell

/-!

## E. Parity

-/

/-- The standard boost at the parity-reflected four-momentum is the inverse of the standard boost
at the four-momentum `p`. A mirror reverses the momentum of the boosted particle, and turns the
boost from rest into the boost back to rest. -/
lemma standardBoost_parity_smul (p : Vector 3) :
    standardBoost c hm ((LorentzGroup.parity : LorentzGroup 3) • p) = (standardBoost c hm p)⁻¹ := by
  have hiff := Vector.lorentzGroup_smul_mem_massShell_iff (c := c) (m := m) (p := p)
    (isOrthochronous_parity (d := 3))
  by_cases hp : p ∈ Vector.massShell c m
  · have hq : (LorentzGroup.parity : LorentzGroup 3) • p + Vector.restMomentum c m =
        (LorentzGroup.parity : LorentzGroup 3) • (p + Vector.restMomentum c m) := by
      rw [Vector.smul_add, Vector.parity_smul_restMomentum]
    refine Subtype.ext ?_
    rw [coe_standardBoost hm (hiff.mpr hp), coe_standardBoost_inv hm hp, hq,
      Vector.minkowskiProduct_invariant, Vector.toHermitianMatrix_parity_smul]
  · rw [standardBoost_of_notMem hm hp, standardBoost_of_notMem hm (mt hiff.mp hp), inv_one]

/-- The standard boost at the parity-reflected four-momentum is the parity conjugate of the
standard boost at the four-momentum `p`. -/
lemma standardBoost_parity_smul_eq_parityConjugation (p : Vector 3) :
    standardBoost c hm ((LorentzGroup.parity : LorentzGroup 3) • p) =
      parityConjugation (standardBoost c hm p) := by
  rw [standardBoost_parity_smul,
    parityConjugation_of_isHermitian (conjTranspose_standardBoost hm p)]

/-- The standard boost at the parity-reflected four-momentum carries each spatial basis vector to
minus the parity reflection of its image under the standard boost at the four-momentum `p`. -/
lemma toLorentzGroup_standardBoost_parity_smul_smul_basis_inr (p : Vector 3) (i : Fin 3) :
    toLorentzGroup (standardBoost c hm ((LorentzGroup.parity : LorentzGroup 3) • p)) •
        Vector.basis (Sum.inr i) =
      -((LorentzGroup.parity : LorentzGroup 3) • toLorentzGroup (standardBoost c hm p) •
        Vector.basis (Sum.inr i)) := by
  rw [standardBoost_parity_smul_eq_parityConjugation,
    ← toLorentzGroup_parityConjugation_smul_parity_smul, parity_smul_basis_inr, Vector.smul_neg,
    neg_neg]

/-- A Poincaré transformation reflected by parity has the same Wigner element, with respect to the
standard boosts, at the parity-reflected four-momentum. -/
lemma wignerElement_standardBoost_parity_smul (g : ISL2C) (b : SpaceTime 3)
    (hp : p ∈ Vector.massShell c m) :
    wignerElement (standardBoost c hm) ⟨b, parityConjugation g.lorentz⟩
      ((LorentzGroup.parity : LorentzGroup 3) • p) = wignerElement (standardBoost c hm) g p := by
  set W := wignerElement (standardBoost c hm) g p
  have hW : parityConjugation W = W := parityConjugation_of_mem_specialUnitaryGroup
    ((Vector.mem_comap_stabilizer_restMomentum_iff hm.ne' W).mp
      ((standardBoost c hm).wignerElement_mem_comap_stabilizer g
        ((Set.ext_iff.1 (Vector.massShell_eq_orbit_restMomentum hm) p).1 hp)))
  rw [wignerElement_eq_iff, momentumAction_smul_parity_smul,
    standardBoost_parity_smul_eq_parityConjugation, standardBoost_parity_smul_eq_parityConjugation,
    ← hW, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg parityConjugation ((wignerElement_eq_iff _ g p W).1 rfl)

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, the Wigner element of parity is the identity at every four-momentum. -/
lemma parityWignerElement_standardBoost (p : Vector 3) :
    parityWignerElement (standardBoost c hm) 1 p = 1 := by
  rw [parityWignerElement_eq, one_mul, standardBoost_parity_smul_eq_parityConjugation, map_inv,
    inv_mul_cancel]

/-- For a four-momentum `k` on the massive orbit, the Wigner element of a Poincaré transformation,
with respect to the standard boosts, at the momentum it sends to the reversal of `k` equals that of
its parity reflection at the momentum it sends to `k`. -/
lemma wignerElement_standardBoost_inv_lorentz_smul_momentumReversal (g : ISL2C) (b : SpaceTime 3)
    (k : MulAction.orbit (restricted 3) (Vector.restMomentum c m)) :
    wignerElement (standardBoost c hm) g
        (toRestrictedLorentzGroup g⁻¹.lorentz • (Vector.momentumReversal _ k : Vector 3)) =
      wignerElement (standardBoost c hm) ⟨b, parityConjugation g.lorentz⟩
        (toRestrictedLorentzGroup (⟨b, parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz •
          (k : Vector 3)) := by
  set k' := toRestrictedLorentzGroup (⟨b, parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz • k
  have hk : (Vector.momentumReversal _ k' : Vector 3) ∈ Vector.massShell c m :=
    (Set.ext_iff.1 (Vector.massShell_eq_orbit_restMomentum hm) _).2 (Vector.momentumReversal _ k').2
  rw [toRestrictedLorentzGroup_inv_lorentz_smul_coe_momentumReversal g b k,
    ← wignerElement_standardBoost_parity_smul hm g b hk, Vector.coe_momentumReversal_apply,
    parity_smul_parity_smul]
  rfl

/-!

## F. The Lorentz transformation of the standard boost

-/

/-- On the positive-energy mass shell, the Lorentz transformation of the standard boost at the
four-momentum `p` sends a four-vector `x` to a combination of `x`, of `p` plus the rest momentum,
and of the time basis vector. -/
lemma toLorentzGroup_standardBoost_smul (hp : p ∈ Vector.massShell c m) (x : Vector 3) :
    toLorentzGroup (standardBoost c hm p) • x =
      (⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ)⁻¹ •
        ((2 * x.timeComponent) • ((2 * (p + Vector.restMomentum c m).timeComponent) •
          (p + Vector.restMomentum c m) - ⟪p + Vector.restMomentum c m,
            p + Vector.restMomentum c m⟫ₘ • Vector.basis (Sum.inl 0)) -
        ((2 * ⟪p + Vector.restMomentum c m, x⟫ₘ) • (p + Vector.restMomentum c m) -
          ⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ • x)) := by
  have hN := Vector.minkowskiProduct_add_restMomentum_self_pos hm hp
  refine Vector.toHermitianMatrix_injective ?_
  rw [← mul_toHermitianMatrix_mul_conjTranspose, conjTranspose_standardBoost,
    coe_standardBoost hm hp]
  generalize p + Vector.restMomentum c m = a at hN ⊢
  have hs : ((√⟪a, a⟫ₘ : ℝ) : ℂ)⁻¹ * ((√⟪a, a⟫ₘ : ℝ) : ℂ)⁻¹ = ((⟪a, a⟫ₘ⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hN.le, Complex.ofReal_inv]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hs, Complex.coe_smul]
  rw [eq_sub_of_add_eq (Vector.toHermitianMatrix_add_adjugate x), mul_sub, sub_mul,
    Vector.toHermitianMatrix_mul_adjugate_mul_toHermitianMatrix, mul_smul_comm, mul_one,
    smul_mul_assoc, Vector.toHermitianMatrix_mul_self]
  simp only [map_sub, map_smul, Vector.toHermitianMatrix_basis, pauliSelfAdjoint'_inl_val,
    pauliMatrix_inl_zero_eq_one]

/-- On the positive-energy mass shell, the Lorentz transformation of the standard boost at the
four-momentum `p` is Physlib's generalized boost from the four-velocity at rest to the
four-velocity `p / (m c)` of the particle of mass `m`, with `c` the speed of light. -/
lemma toLorentzGroup_standardBoost (hp : p ∈ Vector.massShell c m) :
    toLorentzGroup (standardBoost c hm p) = generalizedBoost 0
      ⟨(m * c.val)⁻¹ • p, Vector.inv_smul_mem_velocity_of_mem_massShell hm hp⟩ := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hp0 := Vector.timeComponent_pos_of_mem_massShell hp
  have h (x : Vector 3) : toLorentzGroup (standardBoost c hm p) • x =
      generalizedBoost 0 ⟨(m * c.val)⁻¹ • p,
        Vector.inv_smul_mem_velocity_of_mem_massShell hm hp⟩ • x := by
    rw [toLorentzGroup_standardBoost_smul hm hp, generalizedBoost_apply_expand,
      Vector.minkowskiProduct_add_restMomentum_self hp, Vector.minkowskiProduct_symm _ x]
    simp only [Velocity.coe_zero, Vector.restMomentum_eq_smul_basis, map_add, map_smul,
      Vector.timeComponent_add, Vector.timeComponent_smul, smul_eq_mul,
      Vector.minkowskiProduct_basis_inl_left, Vector.minkowskiProduct_basis_right,
      minkowskiMatrix.inl_0_inl_0, one_mul, ← Vector.timeComponent_eq_apply_inl_zero,
      Vector.timeComponent_basis_sum_inl]
    match_scalars <;> field_simp <;> ring
  exact Subtype.ext (Matrix.ext fun μ ν => by
    rw [← Vector.lorentzGroup_smul_basis_apply, ← Vector.lorentzGroup_smul_basis_apply, h])

private lemma toLorentzGroup_standardBoost_val_apply (hp : p ∈ Vector.massShell c m)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (toLorentzGroup (standardBoost c hm p)).1 μ ν = (1 : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
      μ ν + 2 * minkowskiMatrix ν ν * Vector.basis (Sum.inl 0) ν * ((m * c.val)⁻¹ * p μ) -
      minkowskiMatrix ν ν * (Vector.basis (Sum.inl 0) μ + (m * c.val)⁻¹ * p μ) *
        (Vector.basis (Sum.inl 0) ν + (m * c.val)⁻¹ * p ν) /
        (1 + (m * c.val)⁻¹ * p.timeComponent) := by
  rw [toLorentzGroup_standardBoost hm hp, generalizedBoost_apply_eq_toCoord]
  simp only [Velocity.coe_zero, Vector.apply_smul, smul_eq_mul, map_smul,
    Vector.minkowskiProduct_basis_inl_left]

/-- The time-time entry of the Lorentz transformation of the standard boost is the Lorentz factor
of the boosted particle. -/
lemma toLorentzGroup_standardBoost_val_inl_inl (hp : p ∈ Vector.massShell c m) :
    (toLorentzGroup (standardBoost c hm p)).1 (Sum.inl 0) (Sum.inl 0) =
      p.timeComponent / (m * c.val) := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hp0 := Vector.timeComponent_pos_of_mem_massShell hp
  rw [toLorentzGroup_standardBoost_val_apply hm hp, ← Vector.timeComponent_eq_apply_inl_zero]
  simp only [Matrix.one_apply_eq, minkowskiMatrix.inl_0_inl_0, Vector.basis_apply, ↓reduceIte]
  field_simp
  ring

/-- The time column of the Lorentz transformation of the standard boost has, below its time-time
entry, the spatial momentum divided by the mass times the speed of light. -/
lemma toLorentzGroup_standardBoost_val_inr_inl (hp : p ∈ Vector.massShell c m) (i : Fin 3) :
    (toLorentzGroup (standardBoost c hm p)).1 (Sum.inr i) (Sum.inl 0) =
      p (Sum.inr i) / (m * c.val) := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hp0 := Vector.timeComponent_pos_of_mem_massShell hp
  rw [toLorentzGroup_standardBoost_val_apply hm hp]
  simp only [Matrix.one_apply, minkowskiMatrix.inl_0_inl_0, Vector.basis_apply, reduceCtorEq,
    ↓reduceIte]
  field_simp
  ring

/-- The time row of the Lorentz transformation of the standard boost has, after its time-time
entry, the spatial momentum divided by the mass times the speed of light. -/
lemma toLorentzGroup_standardBoost_val_inl_inr (hp : p ∈ Vector.massShell c m) (j : Fin 3) :
    (toLorentzGroup (standardBoost c hm p)).1 (Sum.inl 0) (Sum.inr j) =
      p (Sum.inr j) / (m * c.val) := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hp0 := Vector.timeComponent_pos_of_mem_massShell hp
  rw [toLorentzGroup_standardBoost_val_apply hm hp, ← Vector.timeComponent_eq_apply_inl_zero]
  simp only [Matrix.one_apply, minkowskiMatrix.inr_i_inr_i, Vector.basis_apply, reduceCtorEq,
    ↓reduceIte]
  field_simp
  ring

/-- The spatial block of the Lorentz transformation of the standard boost is the identity plus a
term along the spatial momentum, as for a pure boost. -/
lemma toLorentzGroup_standardBoost_val_inr_inr (hp : p ∈ Vector.massShell c m) (i j : Fin 3) :
    (toLorentzGroup (standardBoost c hm p)).1 (Sum.inr i) (Sum.inr j) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        p (Sum.inr i) * p (Sum.inr j) / (m * c.val * (p.timeComponent + m * c.val)) := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hp0 := Vector.timeComponent_pos_of_mem_massShell hp
  rw [toLorentzGroup_standardBoost_val_apply hm hp]
  simp only [Matrix.one_apply, minkowskiMatrix.inr_i_inr_i, Vector.basis_apply, reduceCtorEq,
    ↓reduceIte, Sum.inr.injEq]
  field_simp
  ring

/-- The Lorentz transformation of the standard boost at every four-momentum `p` is a symmetric
matrix, as a pure boost is. -/
lemma transpose_toLorentzGroup_standardBoost_val (p : Vector 3) :
    (toLorentzGroup (standardBoost c hm p)).1ᵀ = (toLorentzGroup (standardBoost c hm p)).1 := by
  by_cases hp : p ∈ Vector.massShell c m
  · refine Matrix.ext fun μ ν => ?_
    rw [Matrix.transpose_apply]
    rcases μ with μ | i <;> rcases ν with ν | j
    · obtain rfl : μ = 0 := Subsingleton.elim _ _
      obtain rfl : ν = 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : μ = 0 := Subsingleton.elim _ _
      rw [toLorentzGroup_standardBoost_val_inr_inl hm hp,
        toLorentzGroup_standardBoost_val_inl_inr hm hp]
    · obtain rfl : ν = 0 := Subsingleton.elim _ _
      rw [toLorentzGroup_standardBoost_val_inr_inl hm hp,
        toLorentzGroup_standardBoost_val_inl_inr hm hp]
    · rw [toLorentzGroup_standardBoost_val_inr_inr hm hp,
        toLorentzGroup_standardBoost_val_inr_inr hm hp, Matrix.one_apply, Matrix.one_apply,
        mul_comm (p (Sum.inr j))]
      simp only [eq_comm]
  · rw [standardBoost_of_notMem hm hp, map_one, lorentzGroupIsGroup_one_coe, Matrix.transpose_one]

end Lorentz.ISL2C
