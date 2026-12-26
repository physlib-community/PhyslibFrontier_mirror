/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.ExtractEquiv
/-!

# Sums over Wick contractions, by the partner of the first field

## i. Overview

A Wick contraction of the fields `φ₀, …, φₙ` pairs some of them and leaves the others uncontracted.
In a sum over all contractions one can first look at `φ₀`. It is either uncontracted or paired with
one of the remaining fields. Removing it leaves a contraction of `φ₁, …, φₙ`, in which the former
partner of `φ₀` is uncontracted. This recursion underlies proofs of Wick's rule by induction on the
number of fields.

Here each contracted pair `i < j` contributes a factor `G i j`, such as a two-point function. Each
uncontracted field `i` contributes a factor `a i`, such as the value of a classical field.

## ii. Key results

- `WickContraction.prod_insertAndContractNat_none` : the pair factors when the new first field is
  uncontracted.
- `WickContraction.prod_insertAndContractNat_some` : the pair factors when it is paired.
- `WickContraction.sum_prod_mul_prod_uncontracted_succ` : the recursion for the sum over all
  contractions.

## iii. Table of contents

- A. Pair factors after adding a first field
- B. The recursion for the sum over contractions

## iv. References

* G. C. Wick, The Evaluation of the Collision Matrix, Phys. Rev. 80 (1950), 268–272. Wick's rule
  is named after this paper. Its abstract on p. 268 announces an algebraic theorem that simplifies
  Dyson's reduction of the S-matrix to a sum over Feynman graphs.
  <https://doi.org/10.1103/PhysRev.80.268>. [ref: wick_1950]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 4.3 (Wick's
  theorem, which writes a time-ordered product of free fields as a normal-ordered sum over all
  possible contractions of pairs of them). [ref: peskin_schroeder_qft]
* Wikipedia contributors, Wick's theorem, section Statement of the theorem (contractions of a
  product of fields). <https://en.wikipedia.org/wiki/Wick%27s_theorem#Statement_of_the_theorem>.
  [ref: wikipedia_wicks_theorem]

-/

@[expose] public section

namespace WickContraction

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-!

## A. Pair factors after adding a first field

-/

/-- Adding an uncontracted first field to a Wick contraction `c` does not change the product of the
factors `G i j` of the contracted pairs. -/
lemma prod_insertAndContractNat_none (c : WickContraction n) (G : Fin (n + 1) → Fin (n + 1) → R) :
    ∏ p, G ((c.insertAndContractNat 0 none).fstFieldOfContract p)
        ((c.insertAndContractNat 0 none).sndFieldOfContract p) =
      ∏ p, G (c.fstFieldOfContract p).succ (c.sndFieldOfContract p).succ := by
  rw [← (Equiv.ofBijective _ (insertLift_none_bijective (c := c) 0)).prod_comp]
  exact Finset.prod_congr rfl fun p _ => by simp

/-- Adding a first field to a Wick contraction `c` and pairing it with the uncontracted field `j`
multiplies the product of the pair factors by the factor `G 0 j.succ` of the new pair. -/
lemma prod_insertAndContractNat_some (c : WickContraction n) (j : c.uncontracted)
    (G : Fin (n + 1) → Fin (n + 1) → R) :
    ∏ p, G ((c.insertAndContractNat 0 (some j)).fstFieldOfContract p)
        ((c.insertAndContractNat 0 (some j)).sndFieldOfContract p) =
      G 0 j.1.succ * ∏ p, G (c.fstFieldOfContract p).succ (c.sndFieldOfContract p).succ := by
  have hfst := (c.insertAndContractNat 0 (some j)).eq_fstFieldOfContract_of_mem
    (insertLiftSome 0 j (.inl ())) 0 j.1.succ (by simp [insertLiftSome])
    (by simp [insertLiftSome]) (Fin.succ_pos _)
  have hsnd := (c.insertAndContractNat 0 (some j)).eq_sndFieldOfContract_of_mem
    (insertLiftSome 0 j (.inl ())) 0 j.1.succ (by simp [insertLiftSome])
    (by simp [insertLiftSome]) (Fin.succ_pos _)
  rw [← (Equiv.ofBijective _ (insertLiftSome_bijective (c := c) 0 j)).prod_comp,
    Fintype.prod_sum_type, Fintype.prod_unique]
  exact congrArg₂ _ (congrArg₂ G hfst hsnd)
    (Finset.prod_congr rfl fun p _ => by simp [insertLiftSome])

/-!

## B. The recursion for the sum over contractions

-/

/-- A sum over all Wick contractions of `n + 1` fields equals a sum over the contractions of the
last `n` fields. Each contracted pair `i < j` has the factor `G i j`, and each uncontracted field
`i` has the factor `a i`. The first field is either uncontracted or paired with a field that the
smaller contraction leaves uncontracted. -/
lemma sum_prod_mul_prod_uncontracted_succ (G : Fin (n + 1) → Fin (n + 1) → R)
    (a : Fin (n + 1) → R) :
    ∑ c : WickContraction (n + 1),
      (∏ p, G (c.fstFieldOfContract p) (c.sndFieldOfContract p)) * ∏ i ∈ c.uncontracted, a i =
    ∑ c : WickContraction n,
      (∏ p, G (c.fstFieldOfContract p).succ (c.sndFieldOfContract p).succ) *
        (a 0 * ∏ i ∈ c.uncontracted, a i.succ +
          ∑ j ∈ c.uncontracted, G 0 j.succ * ∏ i ∈ c.uncontracted.erase j, a i.succ) := by
  have hsum (f : WickContraction (n + 1) → R) : ∑ c, f c =
      ∑ c : WickContraction n, ∑ k, f (c.insertAndContractNat 0 k) :=
    ((extractEquiv 0).symm.sum_comp f).symm.trans (Fintype.sum_sigma _)
  refine (hsum _).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [Fintype.sum_option, prod_insertAndContractNat_none, insertAndContractNat_none_uncontracted,
    mul_add, Finset.mul_sum, ← Finset.sum_coe_sort c.uncontracted]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [prod_insertAndContractNat_some, insertAndContractNat_some_uncontracted, Finset.prod_map]
    simp only [Fin.succAboveEmb_apply, Fin.succAbove_zero]
    ring

end WickContraction
