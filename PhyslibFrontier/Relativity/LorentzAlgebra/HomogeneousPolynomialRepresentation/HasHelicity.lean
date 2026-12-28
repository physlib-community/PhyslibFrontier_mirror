/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.HomogeneousPolynomialRepresentation.Basic
/-!

# The helicity of massless spin `n / 2` states

## i. Overview

The spin `n / 2` states of one chirality are the homogeneous polynomials of degree `n` in two
variables. The Lorentz algebra acts on them by `homogeneousPolynomialRepresentation n`, the
representation `(n / 2, 0)`. For `n = 1` these are the left-handed Weyl spinors, whose massless
states have the single helicity `-1 / 2`. Here we show that every spin `n / 2` representation of
this chirality has a single helicity, `-n / 2`, at every massless four-momentum.

Take first a massless particle of energy `E` moving along the z axis, with `c` the speed of light.
The x and y components of its Pauli–Lubanski vector act on the spin states as multiples of the
operator that lowers the spin component along the z axis by one. A state of definite helicity is
annihilated by both. So it is a multiple of the state of lowest spin component `-n / 2`, the last
vector of the orthonormal basis `Lorentz.SL2C.spinStateBasis n`. The time and z components then
give the helicity `-n / 2`. The same state carries the one-dimensional representation of the
massless little group of helicity `-n / 2`. That is the group side of the same statement, in the
module `SL2C.HomogeneousPolynomialRepresentation.HelicityRep`.

The representation of the Lorentz algebra is covariant under the group representation
`Lorentz.SL2C.homogeneousPolynomialRepresentation n`. So helicity is Lorentz invariant on these
states. Every massless four-momentum is a Lorentz transform of one along the z axis. So the states
of definite helicity at any massless four-momentum have helicity `-n / 2`.

## ii. Key results

- `homogeneousPolynomialRepresentation_pauliLubanski_masslessMomentum_inr_zero_eq_zero_iff` : along
  the z axis, the x component of the Pauli–Lubanski vector annihilates exactly the multiples of the
  state of lowest spin component (in the namespace `lorentzAlgebra`).
- `lorentzAlgebra.hasHelicity_homogeneousPolynomialRepresentation_masslessMomentum_iff` : along the
  z axis, the nonzero states of definite helicity are the multiples of the state of lowest spin
  component, of helicity `-n / 2`.
- `lorentzAlgebra.hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_iff` :
  helicity is Lorentz invariant.
- `hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_masslessMomentum_iff` : the
  states of definite helicity at every Lorentz transform of the z axis momentum (in the namespace
  `lorentzAlgebra`).
- `lorentzAlgebra.exists_hasHelicity_homogeneousPolynomialRepresentation_iff` : at every massless
  four-momentum the only helicity is `-n / 2`.

## iii. Table of contents

- A. Motion along the z axis
- B. Every massless four-momentum

## iv. References

* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massless fields, subsection
  Helicity representations (for massless particles `W^μ = λ P^μ`, with the helicity `λ`).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Helicity_representations>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Representation theory of the Lorentz group, subsection
  (m, n)-representations of so(3; 1) (the representation `(m, 0)` of one chirality).
  <https://en.wikipedia.org/wiki/Representation_theory_of_the_Lorentz_group#(m,_n)-representations_of_so(3;_1)>.
  [ref: wikipedia_representation_theory_of_the_lorentz_group]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2 (the little group of a massless momentum and its generators).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

open Matrix Complex MvPolynomial MatrixGroups
open Lorentz.SL2C (spinStateBasis)

namespace lorentzAlgebra

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Motion along the z axis

-/

/-- The state of lowest spin component `-n / 2` along the z axis has helicity `-n / 2`, for a
massless particle of energy `E` moving along the z axis. -/
lemma hasHelicity_homogeneousPolynomialRepresentation_masslessMomentum_spinStateBasis_last
    (n : ℕ) :
    HasHelicity (homogeneousPolynomialRepresentation n) (Lorentz.Vector.masslessMomentum c E 2)
      (spinStateBasis n (Fin.last n)) (-(n / 2)) := by
  refine hasHelicity_iff.mpr fun μ => (spinStateBasis n).repr.injective (Finsupp.ext fun l => ?_)
  rw [Module.End.smul_def, map_smul, map_smul, smul_apply, smul_apply,
    ← LinearMap.toMatrix_apply, toMatrix_homogeneousPolynomialRepresentation_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  have := l.isLt
  match μ with
  | Sum.inl μ =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl,
      Lorentz.Vector.masslessMomentum_apply_inl]
    split_ifs <;> simp_all
    linear_combination (n * E / c.val / 2 : ℂ) * I_sq
  | Sum.inr 0 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
      Lorentz.Vector.masslessMomentum_apply_inr]
    split_ifs <;> simp_all
    omega
  | Sum.inr 1 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one,
      Lorentz.Vector.masslessMomentum_apply_inr]
    split_ifs <;> simp_all
    omega
  | Sum.inr 2 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two,
      Lorentz.Vector.masslessMomentum_apply_inr]
    split_ifs <;> simp_all
    linear_combination (n * E / c.val / 2 : ℂ) * I_sq

/-- For a massless particle of nonzero energy `E` moving along the z axis, the x component of the
Pauli–Lubanski vector annihilates a spin `n / 2` state `f` exactly when `f` is a multiple of the
state of lowest spin component. -/
lemma homogeneousPolynomialRepresentation_pauliLubanski_masslessMomentum_inr_zero_eq_zero_iff
    (hE : E ≠ 0) {n : ℕ} (f : homogeneousSubmodule (Fin 2) ℂ n) :
    homogeneousPolynomialRepresentation n
        (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 0)) f = 0 ↔
      f ∈ Submodule.span ℂ {spinStateBasis n (Fin.last n)} := by
  refine ⟨fun hx => ?_, fun hmem => ?_⟩
  · have hk (k : Fin (n + 1)) (hk : k ≠ Fin.last n) : (spinStateBasis n).repr f k = 0 := by
      have hl : (k : ℕ) + 1 < n + 1 := by have := Fin.val_lt_last hk; omega
      have h' := congrFun (LinearMap.toMatrix_mulVec_repr (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n
          (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 0))) f) ⟨k + 1, hl⟩
      rw [hx, map_zero, FunLike.coe_zero, Pi.zero_apply, mulVec, dotProduct,
        Finset.sum_eq_single k] at h'
      · rw [toMatrix_homogeneousPolynomialRepresentation_apply,
          leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero] at h'
        simp [hE, c.val_ne_zero] at h'
        have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n)
        rcases h' (by simp [Fin.ext_iff]) (by omega) with h0 | h0
        · rw [Real.sqrt_eq_zero'] at h0
          nlinarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
        · exact h0
      · intro k' _ hk'
        rw [toMatrix_homogeneousPolynomialRepresentation_apply,
          leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero]
        simp [Fin.val_ne_of_ne hk']
      · simp
    refine Submodule.mem_span_singleton.mpr ⟨(spinStateBasis n).repr f (Fin.last n), ?_⟩
    conv_rhs => rw [← (spinStateBasis n).sum_repr f]
    rw [Finset.sum_eq_single (Fin.last n) (fun k _ hk' => by rw [hk k hk', zero_smul]) (by simp)]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul, ← Module.End.smul_def,
      (hasHelicity_homogeneousPolynomialRepresentation_masslessMomentum_spinStateBasis_last
        n).pauliLubanski_smul_eq_zero (by simp [Lorentz.Vector.masslessMomentum_apply_inr]),
      smul_zero]

/-- For a massless particle of nonzero energy `E` moving along the z axis, a nonzero spin `n / 2`
state `f` has helicity `h` exactly when `h = -(n / 2)` and `f` is a multiple of the state of lowest
spin component. -/
lemma hasHelicity_homogeneousPolynomialRepresentation_masslessMomentum_iff (hE : E ≠ 0) {n : ℕ}
    {f : homogeneousSubmodule (Fin 2) ℂ n} (hf : f ≠ 0) (h : ℝ) :
    HasHelicity (homogeneousPolynomialRepresentation n) (Lorentz.Vector.masslessMomentum c E 2) f
      h ↔ h = -(n / 2) ∧ f ∈ Submodule.span ℂ {spinStateBasis n (Fin.last n)} := by
  have hspan (hmem : f ∈ Submodule.span ℂ {spinStateBasis n (Fin.last n)}) :
      HasHelicity (homogeneousPolynomialRepresentation n) (Lorentz.Vector.masslessMomentum c E 2)
        f (-(n / 2)) := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    exact (hasHelicity_homogeneousPolynomialRepresentation_masslessMomentum_spinStateBasis_last
      n).smul a
  refine ⟨fun H => ?_, fun ⟨hh, hmem⟩ => hh ▸ hspan hmem⟩
  have hmem :=
    (homogeneousPolynomialRepresentation_pauliLubanski_masslessMomentum_inr_zero_eq_zero_iff hE f).1
      (H.pauliLubanski_smul_eq_zero (by simp [Lorentz.Vector.masslessMomentum_apply_inr]))
  exact ⟨H.unique (hspan hmem) (Lorentz.Vector.masslessMomentum_ne_zero hE 2) hf, hmem⟩

/-!

## B. Every massless four-momentum

-/

/-- Helicity is Lorentz invariant on the spin `n / 2` states. A state `f` has helicity `h` at a
four-momentum `p` exactly when its transform by an `SL(2, ℂ)` matrix `A` has helicity `h` at the
transformed four-momentum. -/
lemma hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_iff (n : ℕ)
    (A : SL(2, ℂ)) (p : Lorentz.Vector 3) (f : homogeneousSubmodule (Fin 2) ℂ n) (h : ℝ) :
    HasHelicity (homogeneousPolynomialRepresentation n) (Lorentz.SL2C.toLorentzGroup A • p)
      (Lorentz.SL2C.homogeneousPolynomialRepresentation n A f) h ↔
      HasHelicity (homogeneousPolynomialRepresentation n) p f h := by
  refine hasHelicity_lorentzGroup_smul_iff (A := Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ n))
    (V := homogeneousSubmodule (Fin 2) ℂ n)
    (Lorentz.SL2C.toLorentzGroup_det_one A)
    ((Lorentz.SL2C.homogeneousPolynomialRepresentation n).asGroupHom A) fun X => ?_
  rw [homogeneousPolynomialRepresentation_adjointAction,
    ← map_inv (Lorentz.SL2C.homogeneousPolynomialRepresentation n).asGroupHom,
    Representation.asGroupHom_apply, Representation.asGroupHom_apply]

/-- A massless particle of nonzero energy `E` moving along the z axis is seen by another observer,
related by the Lorentz transformation of an `SL(2, ℂ)` matrix `A`. In that frame a nonzero spin
`n / 2` state `f` has helicity `h` exactly when `h = -(n / 2)` and `f` is a multiple of the
transformed state of lowest spin component. -/
lemma hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_masslessMomentum_iff
    (hE : E ≠ 0) {n : ℕ} (A : SL(2, ℂ)) {f : homogeneousSubmodule (Fin 2) ℂ n} (hf : f ≠ 0)
    (h : ℝ) :
    HasHelicity (homogeneousPolynomialRepresentation n)
      (Lorentz.SL2C.toLorentzGroup A • Lorentz.Vector.masslessMomentum c E 2) f h ↔
      h = -(n / 2) ∧ f ∈ Submodule.span ℂ
        {Lorentz.SL2C.homogeneousPolynomialRepresentation n A (spinStateBasis n (Fin.last n))} := by
  obtain ⟨g, rfl⟩ : ∃ g, f = Lorentz.SL2C.homogeneousPolynomialRepresentation n A g :=
    ⟨_, (Representation.self_inv_apply _ A f).symm⟩
  rw [hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_iff,
    hasHelicity_homogeneousPolynomialRepresentation_masslessMomentum_iff hE
      (fun h0 => hf (by rw [h0, map_zero])), Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  refine and_congr_right' (exists_congr fun a => ?_)
  rw [← (Lorentz.SL2C.homogeneousPolynomialRepresentation n A).map_smul,
    (Representation.apply_bijective _ A).injective.eq_iff]

/-- At every four-momentum `p` on the positive-energy massless shell, the spin `n / 2` states have
the single helicity `-n / 2`. Some nonzero state has helicity `h` at `p` exactly when
`h = -(n / 2)`. -/
lemma exists_hasHelicity_homogeneousPolynomialRepresentation_iff {n : ℕ} {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c 0) (h : ℝ) :
    (∃ f : homogeneousSubmodule (Fin 2) ℂ n, f ≠ 0 ∧
      HasHelicity (homogeneousPolynomialRepresentation n) p f h) ↔ h = -(n / 2) := by
  obtain ⟨A, rfl⟩ := Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  refine ⟨fun ⟨f, hf, H⟩ =>
    ((hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_masslessMomentum_iff
      one_ne_zero A hf h).1 H).1, fun hh => ?_⟩
  have hb : Lorentz.SL2C.homogeneousPolynomialRepresentation n A
      (spinStateBasis n (Fin.last n)) ≠ 0 :=
    (map_ne_zero_iff _ (Representation.apply_bijective _ A).injective).2
      ((spinStateBasis n).ne_zero _)
  exact ⟨_, hb,
    (hasHelicity_homogeneousPolynomialRepresentation_toLorentzGroup_smul_masslessMomentum_iff
      one_ne_zero A hb h).2 ⟨hh, Submodule.mem_span_singleton_self _⟩⟩

end lorentzAlgebra
