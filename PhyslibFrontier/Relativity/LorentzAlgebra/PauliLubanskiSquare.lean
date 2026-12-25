/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.Basic
public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski
/-!

# The square of the Pauli–Lubanski vector

## i. Overview

The square `W² = W_μ W^μ` of the Pauli–Lubanski vector is a Casimir of the Poincaré algebra. With
the square `P² = P_μ P^μ` of the four-momentum it labels the irreducible representations in
Wigner's classification. For a massive particle it measures the spin `s`, and for a massless
particle of definite helicity it vanishes.

On states of a fixed four-momentum `p`, the Pauli–Lubanski vector is a combination of Lorentz
generators, `lorentzAlgebra.pauliLubanski p μ`, written `W^μ` here. The spin degrees of freedom
carry a representation `ρ` of the Lorentz algebra. We let `ρ` take values in any real associative
algebra, with the commutator as Lie bracket. For example, it may take values in the linear maps of
a space of spin states. The square of the Pauli–Lubanski vector is then
`lorentzAlgebra.pauliLubanskiSquare ρ p`, the sum over `μ` of `minkowskiMatrix μ μ` times
`ρ(W^μ) * ρ(W^μ)`. The diagonal entries of the Minkowski matrix lower one index.

Physlib's metric is mostly minus and its generators are real matrices, with no factor `i`.
Write `J_j` for the rotation generator `rotation j` and `K_j` for the boost generator `boost j`.
The Hermitian spin operators are the imaginary unit times the represented rotation generators
`ρ(J_j)`. So the familiar `W² = -m² s(s + 1)` of a massive particle of spin `s` becomes
`(m c)² s(s + 1)` here, with `m` the mass and `c` the speed of light. At rest only the spatial
components contribute, and the square is `-(m c)² ∑ j, ρ(J_j)²`. For a massless four-momentum
along `z`, the time component and the `z` component cancel. Only the two transverse generators of
null rotations, `J₀ + K₁` and `J₁ - K₀`, remain. The square is `-(E / c)²` times the sum of their
represented squares, with `E` the energy.

The basic example is the defining representation of the Lorentz algebra on four-vectors, given by
the inclusion `LieSubalgebra.incl lorentzAlgebra` into the `4 × 4` matrices. There `W²` sends a
four-vector `v` to `2 ⟪p, p⟫ₘ v - 2 ⟪p, v⟫ₘ p`. So a four-vector splits into two parts with a
definite spin. The direction of `p` has spin zero: `W²` annihilates it. The three directions
orthogonal to a massive `p` have spin one: `W²` multiplies them by `2 (m c)²`, and
`s(s + 1) = 2` for `s = 1`. For a nonzero massless `p`, `W²` annihilates the four-vectors
orthogonal to `p`, the photon polarizations of `Lorentz.Vector.PolarizationSpace`. Under a
Lorentz transformation of the four-momentum, `W²` is conjugated by the transformation.

In every representation `ρ`, `W²` commutes with `ρ(X)` for each generator `X` of the little group
of `p`, in particular with each `ρ(W^μ)`. The reason is that such a generator mixes the components
of `W` like those of a four-vector, which keeps the Minkowski square fixed. So `W²` is a
Casimir of the little algebra. On an irreducible representation of the little group it acts as a
number, by Schur's lemma, and this number is the spin or helicity label of Wigner's
classification.

Many spin representations have one chirality. Their boost generators act as a fixed complex number
`a` with `a ^ 2 = -1` times the rotation generators about the same axes. For left-handed Weyl
spinors `a` is minus the imaginary unit, and for dual right-handed Weyl spinors it is the
imaginary unit. A Dirac spinor has both chiralities, so it is not of this kind. In a
representation of one chirality the square of the Pauli–Lubanski vector at every four-momentum
`p` is `-⟪p, p⟫ₘ` times the sum of the squared rotation generators. The terms that mix rotations
and boosts cancel. So a massive particle has the same spin on its whole mass shell as at rest,
and the square vanishes for every massless four-momentum.

## ii. Key results

- `lorentzAlgebra.pauliLubanskiSquare` : the square of the Pauli–Lubanski vector at a fixed
  four-momentum, in a representation of the Lorentz algebra.
- `lorentzAlgebra.pauliLubanskiSquare_restMomentum` : at rest it is minus the square of the product
  of the mass and the speed of light, times the sum of the squared rotation generators.
- `lorentzAlgebra.pauliLubanskiSquare_masslessMomentum` : for a massless four-momentum along `z`
  only the generators of null rotations contribute.
- `lorentzAlgebra.pauliLubanskiSquare_incl_mulVec` : its action on four-vectors in the defining
  representation.
- `lorentzAlgebra.pauliLubanskiSquare_incl_mulVec_of_mem_massShell` : the four-vectors orthogonal
  to a massive four-momentum have spin one.
- `lorentzAlgebra.pauliLubanskiSquare_incl_mulVec_self` : the four-momentum itself has spin zero.
- `lorentzAlgebra.pauliLubanskiSquare_incl_mulVec_eq_zero_of_minkowskiProduct_self_eq_zero` :
  for a massless four-momentum it annihilates the four-vectors orthogonal to it.
- `lorentzAlgebra.pauliLubanskiSquare_incl_lorentzGroup_smul` : in the defining representation it
  is Lorentz covariant.
- `lorentzAlgebra.mul_pauliLubanskiSquare_sub_pauliLubanskiSquare_mul` : the commutator of a
  represented Lorentz generator with the square.
- `lorentzAlgebra.commute_pauliLubanskiSquare_of_mulVec_eq_zero` : the square commutes with the
  generators of the little group, in every representation.
- `lorentzAlgebra.commute_pauliLubanski_pauliLubanskiSquare` : the square commutes with each
  component of the Pauli–Lubanski vector.
- `lorentzAlgebra.pauliLubanskiSquare_of_boost_eq_smul_rotation` : in a representation of one
  chirality the square at every four-momentum `p` is `-⟪p, p⟫ₘ` times the sum of the squared
  rotation generators.

## iii. Table of contents

- A. The square of the Pauli–Lubanski vector
- B. At rest and for massless particles
- C. The defining representation on four-vectors
- D. The square commutes with the little group
- E. Representations of one chirality

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Casimir operators of the Poincaré algebra, among them the square of
  the Pauli–Lubanski vector).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Definition (the commutator
  `[J_μν, W_ρ]`, from which the square is Lorentz invariant).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massless fields (the square
  vanishes in the helicity representations).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massless_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Representation theory of the Lorentz group, subsection
  (m, n)-representations of so(3; 1) (in the representation `(m, 0)` each boost generator is `-i`
  times the rotation generator about the same axis).
  <https://en.wikipedia.org/wiki/Representation_theory_of_the_Lorentz_group#(m,_n)-representations_of_so(3;_1)>.
  [ref: wikipedia_representation_theory_of_the_lorentz_group]
* Wikipedia contributors, Schur's lemma, section Representations of Lie groups and Lie algebras (a
  linear map commuting with an irreducible representation over an algebraically closed field is a
  multiple of the identity).
  <https://en.wikipedia.org/wiki/Schur%27s_lemma#Representations_of_Lie_groups_and_Lie_algebras>.
  [ref: wikipedia_schurs_lemma]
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

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix

namespace lorentzAlgebra

open Lorentz.Vector

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-!

## A. The square of the Pauli–Lubanski vector

-/

/-- The square `W_μ W^μ` of the Pauli–Lubanski vector on states of a fixed four-momentum `p`. The
spin states carry the representation `ρ` of the Lorentz algebra. Write `W^μ` for the component
`pauliLubanski p μ`. The square is the sum over `μ` of `minkowskiMatrix μ μ` times
`ρ(W^μ) * ρ(W^μ)`. It is the Casimir of the Poincaré algebra that measures the spin. -/
noncomputable def pauliLubanskiSquare (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A) (p : Lorentz.Vector 3) : A :=
  ∑ μ, minkowskiMatrix μ μ • (ρ (pauliLubanski p μ) * ρ (pauliLubanski p μ))

/-- The square of the Pauli–Lubanski vector is the square of its time component minus the
squares of its three spatial components. -/
lemma pauliLubanskiSquare_eq (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A) (p : Lorentz.Vector 3) :
    pauliLubanskiSquare ρ p = ρ (pauliLubanski p (Sum.inl 0)) * ρ (pauliLubanski p (Sum.inl 0)) -
      ∑ i, ρ (pauliLubanski p (Sum.inr i)) * ρ (pauliLubanski p (Sum.inr i)) := by
  simp [pauliLubanskiSquare, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Rescaling the four-momentum by a factor rescales the square of the Pauli–Lubanski vector by
the square of this factor. -/
lemma pauliLubanskiSquare_smul (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A) (a : ℝ) (p : Lorentz.Vector 3) :
    pauliLubanskiSquare ρ (a • p) = a ^ 2 • pauliLubanskiSquare ρ p := by
  simp only [pauliLubanskiSquare, pauliLubanski_smul, map_smul, smul_mul_smul_comm,
    Finset.smul_sum, smul_smul, sq]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_comm]

/-!

## B. At rest and for massless particles

-/

variable {c : SpeedOfLight} {m E : ℝ}

/-- For a particle of mass `m` at rest, take the representation `ρ` of the Lorentz algebra on its
spin states. The square of the Pauli–Lubanski vector is minus the square of the product of the
mass and the speed of light `c`, times the sum over `j` of `ρ (rotation j) * ρ (rotation j)`. The
spin operators are the imaginary unit times `ρ (rotation j)`. So this is `(m c)² s(s + 1)` on
states of spin `s`. -/
lemma pauliLubanskiSquare_restMomentum (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A) :
    pauliLubanskiSquare ρ (restMomentum c m) =
      -(m * c.val) ^ 2 • ∑ j, ρ (rotation j) * ρ (rotation j) := by
  simp only [pauliLubanskiSquare_eq, pauliLubanski_restMomentum_inl,
    pauliLubanski_restMomentum_inr, map_zero, map_smul, mul_zero, zero_sub,
    smul_mul_smul_comm, ← Finset.smul_sum, _root_.neg_smul, sq]

/-- For a massless particle of energy `E` moving along the `z` axis, take the representation `ρ` of
the Lorentz algebra on its spin states. The time and `z` components of the Pauli–Lubanski vector
cancel in its square. Only the two generators of null rotations, `rotation 0 + boost 1` and
`rotation 1 - boost 0`, remain. The square is `-(E / c)²` times the sum of the squares of
`ρ (rotation 0 + boost 1)` and `ρ (rotation 1 - boost 0)`, with `c` the speed of light. -/
lemma pauliLubanskiSquare_masslessMomentum (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A) :
    pauliLubanskiSquare ρ (masslessMomentum c E 2) =
      -(E / c.val) ^ 2 • (ρ (rotation 0 + boost 1) * ρ (rotation 0 + boost 1) +
        ρ (rotation 1 - boost 0) * ρ (rotation 1 - boost 0)) := by
  rw [_root_.smul_add]
  simp only [pauliLubanskiSquare_eq, Fin.sum_univ_three, pauliLubanski_masslessMomentum_inl,
    pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one,
    pauliLubanski_masslessMomentum_inr_two, map_smul, smul_mul_smul_comm, _root_.neg_smul, sq]
  abel

/-!

## C. The defining representation on four-vectors

-/

/-- In the defining representation of the Lorentz algebra on four-vectors, the square of the
Pauli–Lubanski vector at the four-momentum `p` sends a four-vector `v` to
`2 ⟪p, p⟫ₘ v - 2 ⟪p, v⟫ₘ p`. -/
lemma pauliLubanskiSquare_incl_mulVec (p v : Lorentz.Vector 3) :
    (⟨pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ v.val⟩ : Lorentz.Vector 3) =
      (2 * ⟪p, p⟫ₘ) • v - (2 * ⟪p, v⟫ₘ) • p := by
  ext μ
  rcases μ with μ | μ <;> fin_cases μ <;>
    simp [pauliLubanskiSquare, Fintype.sum_sum_type, Fin.sum_univ_three, mulVec, dotProduct,
      pauliLubanski_inl, pauliLubanski_inr, Matrix.mul_apply, LieSubalgebra.coe_incl,
      Matrix.sum_apply, rotationGenerator, boostGenerator, minkowskiProduct_toCoord] <;> ring

/-- In the defining representation, the square of the Pauli–Lubanski vector annihilates the
four-momentum itself. So the direction of the four-momentum carries spin zero. -/
lemma pauliLubanskiSquare_incl_mulVec_self (p : Lorentz.Vector 3) :
    pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ p.val = 0 := by
  have h := pauliLubanskiSquare_incl_mulVec p p
  rw [sub_self] at h
  exact congrArg Lorentz.Vector.val h

/-- In the defining representation, the square of the Pauli–Lubanski vector multiplies every
four-vector `v` orthogonal to the four-momentum `p` by `2 ⟪p, p⟫ₘ`. -/
lemma pauliLubanskiSquare_incl_mulVec_of_minkowskiProduct_eq_zero {p v : Lorentz.Vector 3}
    (hv : ⟪p, v⟫ₘ = 0) :
    (⟨pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ v.val⟩ : Lorentz.Vector 3) =
      (2 * ⟪p, p⟫ₘ) • v := by
  rw [pauliLubanskiSquare_incl_mulVec, hv, mul_zero, zero_smul, sub_zero]

/-- In the defining representation, the four-vectors orthogonal to a four-momentum `p` on the
positive-energy mass shell of mass `m` carry spin one. The square of the Pauli–Lubanski vector
multiplies them by twice the square of the product of the mass and the speed of light `c`. This
is `(m c)² s(s + 1)` with `s = 1`. -/
lemma pauliLubanskiSquare_incl_mulVec_of_mem_massShell {p v : Lorentz.Vector 3}
    (hp : p ∈ massShell c m) (hv : ⟪p, v⟫ₘ = 0) :
    (⟨pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ v.val⟩ : Lorentz.Vector 3) =
      (2 * (m * c.val) ^ 2) • v := by
  rw [pauliLubanskiSquare_incl_mulVec_of_minkowskiProduct_eq_zero hv,
    minkowskiProduct_self_eq_of_mem_massShell hp]

/-- In the defining representation, for a four-momentum `p` with `⟪p, p⟫ₘ = 0`, the square of the
Pauli–Lubanski vector sends a four-vector `v` to a multiple of `p`, namely `-2 ⟪p, v⟫ₘ p`. -/
lemma pauliLubanskiSquare_incl_mulVec_of_minkowskiProduct_self_eq_zero {p : Lorentz.Vector 3}
    (hp : ⟪p, p⟫ₘ = 0) (v : Lorentz.Vector 3) :
    (⟨pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ v.val⟩ : Lorentz.Vector 3) =
      -(2 * ⟪p, v⟫ₘ) • p := by
  rw [pauliLubanskiSquare_incl_mulVec, hp, mul_zero, zero_smul, zero_sub, _root_.neg_smul]

/-- In the defining representation, for a four-momentum `p` with `⟪p, p⟫ₘ = 0`, the square of the
Pauli–Lubanski vector annihilates every four-vector `v` orthogonal to `p`. These are the
polarizations of a massless vector particle, such as the photon, before the gauge modes along `p`
are removed. As in the helicity representations, the square vanishes on them. -/
lemma pauliLubanskiSquare_incl_mulVec_eq_zero_of_minkowskiProduct_self_eq_zero
    {p v : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = 0) (hv : ⟪p, v⟫ₘ = 0) :
    pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ v.val = 0 := by
  have h := pauliLubanskiSquare_incl_mulVec_of_minkowskiProduct_eq_zero hv
  rw [hp, mul_zero, zero_smul] at h
  exact congrArg Lorentz.Vector.val h

/-- In the defining representation, the square of the Pauli–Lubanski vector is Lorentz covariant.
At the four-momentum transformed by a Lorentz transformation `Λ`, it is the square at the old
four-momentum, conjugated by `Λ`: first `Λ⁻¹` acts, then the old square, then `Λ`. -/
lemma pauliLubanskiSquare_incl_lorentzGroup_smul (Λ : LorentzGroup 3) (p : Lorentz.Vector 3) :
    pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) (Λ • p) =
      Λ.1 * pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p * (Λ⁻¹).1 := by
  refine Matrix.ext_iff_mulVec.2 fun v => Lorentz.Vector.mk.inj ?_
  have hv : (⟨(Λ.1 * pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p * (Λ⁻¹).1) *ᵥ v⟩ :
      Lorentz.Vector 3) = Λ • (⟨pauliLubanskiSquare (LieSubalgebra.incl lorentzAlgebra) p *ᵥ
        (Λ⁻¹ • (⟨v⟩ : Lorentz.Vector 3)).val⟩ : Lorentz.Vector 3) := by
    rw [smul_eq_mulVec, smul_eq_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hv, pauliLubanskiSquare_incl_mulVec, pauliLubanskiSquare_incl_mulVec, _root_.smul_sub,
    smul_comm Λ (2 * ⟪p, p⟫ₘ), smul_comm Λ (2 * ⟪p, Λ⁻¹ • _⟫ₘ), smul_inv_smul,
    minkowskiProduct_invariant, ← minkowskiProduct_invariant p (Λ⁻¹ • ⟨v⟩) Λ, smul_inv_smul]

/-!

## D. The square commutes with the little group

-/

/-- The commutator of a Lorentz generator `X` with the square `W²` of the Pauli–Lubanski vector.
The spin states carry the representation `ρ`, and `p` is the four-momentum. Write `W^μ` for
`pauliLubanski p μ`. Write `V^μ` for the Pauli–Lubanski vector at the four-vector
`⟨X.1 *ᵥ p.val⟩`, the change of `p` under `X`. Then `ρ X * W² - W² * ρ X` is the sum over `μ` of
`minkowskiMatrix μ μ` times `ρ(V^μ) * ρ(W^μ) + ρ(W^μ) * ρ(V^μ)`. Only the change of the
four-momentum contributes. The action of `X` on the index of `W` drops out, because the
Minkowski square of a four-vector is Lorentz invariant. -/
lemma mul_pauliLubanskiSquare_sub_pauliLubanskiSquare_mul (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A)
    (X : lorentzAlgebra) (p : Lorentz.Vector 3) :
    ρ X * pauliLubanskiSquare ρ p - pauliLubanskiSquare ρ p * ρ X =
      ∑ μ, minkowskiMatrix μ μ • (ρ (pauliLubanski ⟨X.1 *ᵥ p.val⟩ μ) * ρ (pauliLubanski p μ) +
        ρ (pauliLubanski p μ) * ρ (pauliLubanski ⟨X.1 *ᵥ p.val⟩ μ)) := by
  rw [pauliLubanskiSquare, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  set W : Fin 1 ⊕ Fin 3 → A := fun μ => ρ (pauliLubanski p μ) with hW
  set V : Fin 1 ⊕ Fin 3 → A := fun μ => ρ (pauliLubanski ⟨X.1 *ᵥ p.val⟩ μ) with hV
  have hc (μ : Fin 1 ⊕ Fin 3) : ρ X * W μ - W μ * ρ X = V μ - ∑ ν, X.1 μ ν • W ν := by
    rw [hW, hV, ← Ring.lie_def, ← LieHom.map_lie, lie_pauliLubanski, map_sub, map_sum]
    simp only [map_smul]
  have hS := sum_sum_minkowskiMatrix_mul_smul_eq_zero X (fun μ ν => W ν * W μ + W μ * W ν)
    fun μ ν => add_comm _ _
  have hsq (μ : Fin 1 ⊕ Fin 3) : ρ X * (W μ * W μ) - W μ * W μ * ρ X =
      (V μ * W μ + W μ * V μ) - ∑ ν, X.1 μ ν • (W ν * W μ + W μ * W ν) := by
    have h : ρ X * (W μ * W μ) - W μ * W μ * ρ X =
        (ρ X * W μ - W μ * ρ X) * W μ + W μ * (ρ X * W μ - W μ * ρ X) := by
      noncomm_ring
    rw [h, hc, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, _root_.smul_add, Finset.sum_add_distrib]
    abel
  simp only [hW, hV] at hsq hS
  simp only [mul_smul_comm, smul_mul_assoc, ← _root_.smul_sub, hsq]
  simp only [_root_.smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, hS, sub_zero]

/-- The square of the Pauli–Lubanski vector commutes with every generator `X` of the little group
of the four-momentum `p`, in any representation `ρ` of the Lorentz algebra. So it is a Casimir of
the little algebra. On an irreducible representation of the little group it acts as a number, by
Schur's lemma, and this number labels the spin or the helicity. -/
lemma commute_pauliLubanskiSquare_of_mulVec_eq_zero (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A)
    {X : lorentzAlgebra} {p : Lorentz.Vector 3} (h : X.1 *ᵥ p.val = 0) :
    Commute (ρ X) (pauliLubanskiSquare ρ p) := by
  refine sub_eq_zero.1 ?_
  simp [mul_pauliLubanskiSquare_sub_pauliLubanskiSquare_mul, (val_eq_zero_iff ⟨X.1 *ᵥ p.val⟩).1 h]

/-- The square of the Pauli–Lubanski vector commutes with each of its components at the same
four-momentum `p`, in any representation `ρ` of the Lorentz algebra. -/
lemma commute_pauliLubanski_pauliLubanskiSquare (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A)
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    Commute (ρ (pauliLubanski p μ)) (pauliLubanskiSquare ρ p) :=
  commute_pauliLubanskiSquare_of_mulVec_eq_zero ρ (pauliLubanski_mulVec_eq_zero p μ)

/-!

## E. Representations of one chirality

-/

/-- Take a representation `ρ` of the Lorentz algebra with values in a complex algebra, and a
complex number `a` with `a ^ 2 = -1`. Suppose every boost generator acts as `a` times the rotation
generator about the same axis, `ρ (boost i) = a • ρ (rotation i)`. Such a representation has one
chirality: left-handed Weyl spinors have `a = -I` and dual right-handed Weyl spinors have `a = I`,
with `I` the imaginary unit. Then at every
four-momentum `p` the square of the Pauli–Lubanski vector is `-⟪p, p⟫ₘ` times the sum over `j` of
`ρ (rotation j) * ρ (rotation j)`. So on the positive-energy mass shell it is the same as at rest,
and the spin can be read off in any frame. For massless four-momenta it vanishes. -/
lemma pauliLubanskiSquare_of_boost_eq_smul_rotation [Algebra ℂ A] (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A)
    {a : ℂ} (ha : a ^ 2 = -1) (hρ : ∀ i, ρ (boost i) = a • ρ (rotation i))
    (p : Lorentz.Vector 3) :
    pauliLubanskiSquare ρ p = (-⟪p, p⟫ₘ) • ∑ j, ρ (rotation j) * ρ (rotation j) := by
  set S : Fin 3 → A := fun j => ρ (rotation j) with hS
  set T : Fin 3 → A := fun i => p (Sum.inr (i + 1)) • S (i + 2) - p (Sum.inr (i + 2)) • S (i + 1)
    with hT
  have hW (i : Fin 3) : ρ (pauliLubanski p (Sum.inr i)) = p (Sum.inl 0) • S i - a • T i := by
    rw [pauliLubanski_inr, map_add, map_sub, map_smul, map_smul, map_smul, hρ, hρ, hT, hS]
    simp only [_root_.smul_sub, smul_comm _ a]
    abel
  have hsq (i : Fin 3) : ρ (pauliLubanski p (Sum.inr i)) * ρ (pauliLubanski p (Sum.inr i)) =
      (p (Sum.inl 0) • S i) * (p (Sum.inl 0) • S i) -
        a • ((p (Sum.inl 0) • S i) * T i + T i * (p (Sum.inl 0) • S i)) - T i * T i := by
    rw [hW]
    generalize p (Sum.inl 0) • S i = U
    rw [sub_mul, mul_sub, mul_sub, mul_smul_comm a U (T i), smul_mul_assoc a (T i) U,
      smul_mul_smul_comm, ← sq a, ha]
    module
  have hcross : ∑ i, ((p (Sum.inl 0) • S i) * T i + T i * (p (Sum.inl 0) • S i)) = 0 := by
    simp only [hT, Fin.sum_univ_three, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      Fin.reduceAdd]
    module
  have hTT : ∑ i, T i * T i = (∑ i, p (Sum.inr i) * p (Sum.inr i)) • ∑ j, S j * S j -
      (∑ i, p (Sum.inr i) • S i) * (∑ i, p (Sum.inr i) • S i) := by
    simp only [hT, Fin.sum_univ_three, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, Fin.reduceAdd]
    module
  rw [pauliLubanskiSquare_eq, Finset.sum_congr rfl fun i _ => hsq i, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, hcross, _root_.smul_zero, sub_zero, hTT,
    minkowskiProduct_toCoord, pauliLubanski_inl, map_sum]
  simp only [map_smul, smul_mul_smul_comm, ← Finset.smul_sum]
  module

end lorentzAlgebra
