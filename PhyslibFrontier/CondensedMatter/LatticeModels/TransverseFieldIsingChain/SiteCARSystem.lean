/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.AnnihilationOperator
public import PhyslibFrontier.QuantumMechanics.CARSystem.OfAnnihilation
public import PhyslibFrontier.QuantumMechanics.CARSystem.RightArakiWyss

/-!
# Quasi-free site occupation states of the transverse-field Ising chain

## i. Overview

The Jordan–Wigner fermions give a representation of the CAR on fermionic Fock space.
Both Majoranas are present at each site. The occupation basis consists of quasi-free
vectors, including the empty Fock state. This vacuum refers to the site fermions,
not to the excitations that diagonalize the Hamiltonian.

## ii. Key results

- `siteCARSystem` combines the two site Majoranas into a field with complex labels.
- `isQuasiFree_occupationState` gives Wick's rule for every occupation pattern.
- `isQuasiFree_leftArakiWyss` and `isQuasiFree_rightArakiWyss` give Wick's rule for both
  Araki–Wyss representations on a doubled chain.

## iii. Table of contents

- A. The site fields
- B. Fock states
- C. Araki–Wyss states on a doubled chain

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Jordan–Wigner transformation, https://arxiv.org/pdf/2009.09208#page=12.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace Complex
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

/-! ## A. The site fields -/

/-- The CAR system of the two Majoranas at each site of a chain of length `n`. -/
def siteCARSystem (n : ℕ) : CARSystem (innerₗ (EuclideanSpace ℂ (Fin n)))
    (FermionicFockSpace (Fin n) →L[ℂ] FermionicFockSpace (Fin n)) :=
  CARSystem.ofAnnihilation annihilationOperator annihilationOperator_anticommutation
    annihilationOperator_star_anticommutation

/-- A real unit amplitude selects the first Majorana at a site. -/
lemma siteCARSystem_single_one (i : Fin n) :
    siteCARSystem n (EuclideanSpace.single i 1) = majoranaOperator i := by
  simp [siteCARSystem, CARSystem.ofAnnihilation_single,
    majoranaOperator_eq_star_add_annihilationOperator]

/-- An imaginary unit amplitude selects the self-adjoint partner of the first Majorana. -/
lemma siteCARSystem_single_I (i : Fin n) :
    siteCARSystem n (EuclideanSpace.single i I) = I • skewMajorana i := by
  simp [siteCARSystem, CARSystem.ofAnnihilation_single,
    skewMajorana_eq_star_sub_annihilationOperator, sub_eq_add_neg]

/-! ## B. Fock states -/

/-- Site occupation states are quasi-free with the vacuum contraction conjugated
at occupied sites. -/
lemma isQuasiFree_occupationState (S : Finset (Fin n)) :
    (siteCARSystem n).IsQuasiFree (occupationState S) ∧ ∀ x y,
      (siteCARSystem n).twoPointFunction (occupationState S) x y =
        ∑ i, if i ∈ S then x i * conj (y i) else y i * conj (x i) := by
  apply CARSystem.isQuasiFree_ofAnnihilation annihilationOperator
    annihilationOperator_anticommutation annihilationOperator_star_anticommutation S
  · intro i hi
    simp [annihilationOperator_occupationState, hi]
  · intro i hi
    simp [star_annihilationOperator_occupationState, hi]
  · simp [occupationState, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

/-- The empty site state has the one-particle inner product as its two-point function. -/
lemma twoPointFunction_occupationState_empty (x y : EuclideanSpace ℂ (Fin n)) :
    (siteCARSystem n).twoPointFunction (occupationState ∅) x y = ⟪x, y⟫_ℂ := by
  simp [(isQuasiFree_occupationState ∅).2, PiLp.inner_apply]

/-! ## C. Araki–Wyss states on a doubled chain -/

variable (ρ : Fin n → Set.Icc (0 : ℝ) 1)

/-- The empty state of a doubled chain obeys Wick's rule for the left Araki–Wyss fields
at every choice of site occupations. -/
lemma isQuasiFree_leftArakiWyss :
    ((siteCARSystem (n + n)).leftArakiWyss ρ).IsQuasiFree (occupationState ∅) :=
  (isQuasiFree_occupationState ∅).1.leftArakiWyss ρ

/-- A single doubled chain vacuum realizes every diagonal one-particle density
through the left Araki–Wyss fields. -/
lemma twoPointFunction_leftArakiWyss (x y : EuclideanSpace ℂ (Fin n)) :
    ((siteCARSystem (n + n)).leftArakiWyss ρ).twoPointFunction (occupationState ∅) x y =
      CARSystem.arakiWyssTwoPointFunction ρ x y :=
  CARSystem.twoPointFunction_leftArakiWyss ρ twoPointFunction_occupationState_empty x y

/-- The empty state of a doubled chain obeys Wick's rule for the right Araki–Wyss fields at every
choice of site occupations. -/
lemma isQuasiFree_rightArakiWyss :
    ((siteCARSystem (n + n)).rightArakiWyss ρ).IsQuasiFree (occupationState ∅) :=
  (isQuasiFree_occupationState ∅).1.rightArakiWyss ρ twoPointFunction_occupationState_empty

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- All field correlations of a quasi-free state with diagonal particle and hole
contractions can be reproduced in the empty state of a doubled chain. -/
lemma inner_prod_eq_leftArakiWyss
    {B : CARSystem (innerₗ (EuclideanSpace ℂ (Fin n))) (H →L[ℂ] H)} {Ψ : H}
    (h : B.IsQuasiFree Ψ) (he : ∀ x y, B.twoPointFunction Ψ x y =
      CARSystem.arakiWyssTwoPointFunction ρ x y) (l : List (EuclideanSpace ℂ (Fin n))) :
    ⟪Ψ, (l.map B).prod Ψ⟫_ℂ = ⟪occupationState ∅,
      (l.map ((siteCARSystem (n + n)).leftArakiWyss ρ)).prod (occupationState ∅)⟫_ℂ :=
  h.inner_prod_eq (isQuasiFree_leftArakiWyss ρ)
    (fun x y => (he x y).trans (twoPointFunction_leftArakiWyss ρ x y).symm) l

/-- At zero or unit occupation on each site the doubled vacuum reproduces the field
correlations of the corresponding occupation basis state. -/
lemma inner_prod_occupationState_eq_leftArakiWyss (S : Finset (Fin n))
    (l : List (EuclideanSpace ℂ (Fin n))) :
    ⟪occupationState S, (l.map (siteCARSystem n)).prod (occupationState S)⟫_ℂ =
      ⟪occupationState ∅, (l.map ((siteCARSystem (n + n)).leftArakiWyss
        (fun i => if i ∈ S then 1 else 0))).prod (occupationState ∅)⟫_ℂ := by
  refine inner_prod_eq_leftArakiWyss _ (isQuasiFree_occupationState S).1 ?_ l
  intro x y
  rw [(isQuasiFree_occupationState S).2, CARSystem.arakiWyssTwoPointFunction_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

end Physlib.CondensedMatter.TransverseFieldIsingChain
