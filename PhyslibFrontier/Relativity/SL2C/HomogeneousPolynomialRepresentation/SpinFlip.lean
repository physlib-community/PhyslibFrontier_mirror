/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.CayleyKlein
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.SpinStateBasis
/-!

# The spin flip of spin `n / 2` states

## i. Overview

Time reversal reverses every angular momentum. For a particle at rest it acts on the spin states
by an antilinear map, the spin flip. For spin one-half the spin flip sends the spinor `ξ` to
`metricRaw *ᵥ star ξ`, Physlib's spinor metric `!![0, 1; -1, 0]` times the complex conjugate of
`ξ`. In this module we build the spin flip for every spin `j = n / 2`.

The spin states of spin `n / 2` are the homogeneous polynomials of degree `n` in the two variables
`X 0` and `X 1`. They are the totally symmetric spinors with `n` left-handed indices, on which
`SL(2, ℂ)` acts by `Lorentz.SL2C.homogeneousPolynomialRepresentation n`. The spin flip
`Lorentz.SL2C.homogeneousPolynomialSpinFlip n` applies the spin flip of spin one-half to every
index. On a polynomial it replaces each coefficient by its complex conjugate. It also substitutes
`-X 1` for `X 0` and `X 0` for `X 1`. For `n = 1` this is the spin flip `metricRaw *ᵥ star ξ` of
the components.

It commutes with the lifted rotations, the `SL(2, ℂ)` matrices in `SU(2)`. Applied twice it
multiplies every state by `(-1) ^ n`. It reverses the spin component along the z axis of the
states of the orthonormal basis `Lorentz.SL2C.spinStateBasis n`, up to signs. The antiunitary
spin flip on the Hilbert space `ℂⁿ⁺¹` of spin states is `Lorentz.Vector.spinFlip`.

## ii. Key results

- `Lorentz.SL2C.homogeneousPolynomialSpinFlip` : the spin flip of the spin `n / 2` states.
- `Lorentz.SL2C.homogeneousPolynomialSpinFlip_homogeneousPolynomialRepresentation` : it commutes
  with the lifted rotations.
- `Lorentz.SL2C.homogeneousPolynomialSpinFlip_homogeneousPolynomialSpinFlip` : applied twice it
  multiplies every state by `(-1) ^ n`.
- `Lorentz.SL2C.homogeneousPolynomialSpinFlip_spinStateBasis` : it reverses the spin component
  along the z axis of the basis states.
- `Lorentz.SL2C.spinStateBasis_repr_homogeneousPolynomialSpinFlip` : its action on the coordinates
  in the orthonormal basis of spin states.

## iii. Table of contents

- A. The spin flip
- B. Rotations and the square of the spin flip
- C. The spin states

## iv. References

* Wikipedia, Kramers' theorem, section Mathematical statement and proof, time reversal of spin
  states as the antiunitary `e^{-i π S_y} K`, with `K` complex conjugation, and its square `-1`
  for half-integer spin.
  <https://en.wikipedia.org/wiki/Kramers%27_theorem#Mathematical_statement_and_proof>.
  [ref: wikipedia_kramers_theorem]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, the flipped spin
  state `ξ^{-s} = -i σ² (ξ^s)*` of spin one-half. [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups MvPolynomial

/-!

## A. The spin flip

-/

/-- The spin flip of the spin states of a particle of spin `n / 2`, the homogeneous polynomials of
degree `n` in the two variables `X 0` and `X 1`. It replaces each coefficient by its complex
conjugate and substitutes `-X 1` for `X 0` and `X 0` for `X 1`. So it is antilinear. On a totally
symmetric spinor it applies the spin flip of spin one-half, the spinor metric times the complex
conjugate, to every index. -/
noncomputable def homogeneousPolynomialSpinFlip (n : ℕ) :
    homogeneousSubmodule (Fin 2) ℂ n →ₗ⋆[ℂ] homogeneousSubmodule (Fin 2) ℂ n where
  toFun f := ⟨eval₂Hom (C.comp (starRingEnd ℂ)) ![-X 1, X 0] (f : MvPolynomial (Fin 2) ℂ),
    (mem_homogeneousSubmodule _ _).2 <| by
      simpa only [one_mul, coe_eval₂Hom] using ((mem_homogeneousSubmodule _ _).1 f.2).eval₂
        (C.comp (starRingEnd ℂ)) ![-X 1, X 0] (fun r => isHomogeneous_C _ _) (n := 1)
        fun i => by
          fin_cases i
          · exact (isHomogeneous_X ℂ 1).neg
          · exact isHomogeneous_X ℂ 0⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    simp only [SetLike.val_smul, smul_eq_C_mul, map_mul, eval₂Hom_C, RingHom.coe_comp,
      Function.comp_apply]

lemma coe_homogeneousPolynomialSpinFlip_apply (n : ℕ) (f : homogeneousSubmodule (Fin 2) ℂ n) :
    (homogeneousPolynomialSpinFlip n f : MvPolynomial (Fin 2) ℂ) =
      eval₂Hom (C.comp (starRingEnd ℂ)) ![-X 1, X 0] (f : MvPolynomial (Fin 2) ℂ) :=
  rfl

/-- The spin flip sends each monomial basis state to the monomial with the powers of the two
variables exchanged, up to a sign. -/
lemma homogeneousPolynomialSpinFlip_homogeneousSubmoduleFinTwoBasis (n : ℕ) (k : Fin (n + 1)) :
    homogeneousPolynomialSpinFlip n (homogeneousSubmoduleFinTwoBasis ℂ n k) =
      (-1 : ℂ) ^ (n - k : ℕ) • homogeneousSubmoduleFinTwoBasis ℂ n k.rev := by
  refine Subtype.ext ?_
  have hk : (k.rev : ℕ) = n - k := by rw [Fin.val_rev]; omega
  have hk' : n - (n - (k : ℕ)) = k := by omega
  rw [coe_homogeneousPolynomialSpinFlip_apply, Submodule.coe_smul,
    coe_homogeneousSubmoduleFinTwoBasis, coe_homogeneousSubmoduleFinTwoBasis, hk, hk', map_mul,
    map_pow, map_pow, eval₂Hom_X', eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_pow, smul_eq_C_mul, map_pow, map_neg, map_one, Matrix.cons_val_fin_one]
  ring

/-!

## B. Rotations and the square of the spin flip

-/

/-- The spin flip of the spin `n / 2` states commutes with every lifted rotation, an `SL(2, ℂ)`
matrix in `SU(2)`. -/
lemma homogeneousPolynomialSpinFlip_homogeneousPolynomialRepresentation (n : ℕ) {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (f : homogeneousSubmodule (Fin 2) ℂ n) :
    homogeneousPolynomialSpinFlip n (homogeneousPolynomialRepresentation n A f) =
      homogeneousPolynomialRepresentation n A (homogeneousPolynomialSpinFlip n f) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_cayleyKlein_eq_of_mem_specialUnitaryGroup hA
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialSpinFlip_apply, coe_homogeneousPolynomialRepresentation_apply,
    coe_homogeneousPolynomialRepresentation_apply, coe_homogeneousPolynomialSpinFlip_apply,
    coe_cayleyKlein]
  generalize (f : MvPolynomial (Fin 2) ℂ) = p
  rw [← AlgHom.coe_toRingHom, ← RingHom.comp_apply, ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
  · simp
  · fin_cases i
    · simp [Fin.sum_univ_two, smul_eq_C_mul]
    · simp [Fin.sum_univ_two, smul_eq_C_mul]
      ring

/-- Applying the spin flip twice multiplies every spin `n / 2` state by `(-1) ^ n`. -/
lemma homogeneousPolynomialSpinFlip_homogeneousPolynomialSpinFlip (n : ℕ)
    (f : homogeneousSubmodule (Fin 2) ℂ n) :
    homogeneousPolynomialSpinFlip n (homogeneousPolynomialSpinFlip n f) = (-1 : ℂ) ^ n • f := by
  rw [← homogeneousPolynomialRepresentation_neg_one_apply]
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialSpinFlip_apply, coe_homogeneousPolynomialSpinFlip_apply,
    coe_homogeneousPolynomialRepresentation_apply]
  generalize (f : MvPolynomial (Fin 2) ℂ) = p
  rw [← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
  · simp
  · fin_cases i <;> simp [Fin.sum_univ_two]

/-!

## C. The spin states

-/

/-- The spin flip reverses the spin component along the z axis of each state of the orthonormal
basis of spin `n / 2` states, up to a sign. -/
lemma homogeneousPolynomialSpinFlip_spinStateBasis (n : ℕ) (k : Fin (n + 1)) :
    homogeneousPolynomialSpinFlip n (spinStateBasis n k) =
      (-1 : ℂ) ^ (n - k : ℕ) • spinStateBasis n k.rev := by
  have hk : (k.rev : ℕ) = n - k := by rw [Fin.val_rev]; omega
  have hk' : n - (n - (k : ℕ)) = k := by omega
  rw [spinStateBasis_apply, spinStateBasis_apply, LinearMap.map_smulₛₗ,
    homogeneousPolynomialSpinFlip_homogeneousSubmoduleFinTwoBasis, Complex.conj_ofReal, hk, hk',
    smul_comm, mul_comm ((n - k : ℕ).factorial)]

/-- In the orthonormal basis of spin `n / 2` states, the spin flip reverses the order of the
coordinates of a state and conjugates them, up to alternating signs. -/
lemma spinStateBasis_repr_homogeneousPolynomialSpinFlip (n : ℕ)
    (f : homogeneousSubmodule (Fin 2) ℂ n) (l : Fin (n + 1)) :
    (spinStateBasis n).repr (homogeneousPolynomialSpinFlip n f) l =
      (-1 : ℂ) ^ (l : ℕ) * star ((spinStateBasis n).repr f l.rev) := by
  conv_lhs => rw [← (spinStateBasis n).sum_repr f]
  simp only [map_sum, LinearMap.map_smulₛₗ, homogeneousPolynomialSpinFlip_spinStateBasis,
    smul_smul, map_smul, Module.Basis.repr_self]
  have hl : n - (n - (l : ℕ)) = l := by omega
  rw [sum_apply, Finset.sum_eq_single l.rev
    (fun k _ hk => by simp [show k.rev ≠ l from fun h => hk (by rw [← h, Fin.rev_rev])])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [hl, mul_comm]

end SL2C

end Lorentz
