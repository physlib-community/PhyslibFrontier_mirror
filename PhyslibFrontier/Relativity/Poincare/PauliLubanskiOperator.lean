/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.PauliLubanskiMatrix
public import PhyslibFrontier.Relativity.Poincare.SpinOperator
/-!

# The Pauli–Lubanski operator of a massive particle

## i. Overview

A massive particle of spin `j = n / 2` has a wave function on the orbit of the rest momentum
`restMomentum c m`. Its values are spin states in `ℂⁿ⁺¹`. Here `m` is the mass and `c` the speed of
light. The standard Lorentz transformations `L` carry the rest momentum to each four-momentum `k`
of the orbit. At each `k` the Pauli–Lubanski vector is the matrix
`Lorentz.ISL2C.pauliLubanskiMatrix L n k μ`, for each spacetime index `μ`. The Pauli–Lubanski
operator `Lorentz.ISL2C.pauliLubanskiOperator` applies this matrix to the spin state at every
four-momentum.

The entries of the Lorentz transformation `toLorentzGroup (L k)` grow with the four-momentum. So
the product need not be square integrable. The Pauli–Lubanski operator is only defined on the
states for which the product is square integrable. These states form its domain. So it is an
unbounded operator, like the four-momentum operator `Lorentz.ISL2C.fourMomentumOperator`.

The Pauli–Lubanski operator is a combination of the three spin operators
`Lorentz.ISL2C.spinOperator`. The coefficients are `m * c.val` times the entries of
`toLorentzGroup (L k)` in the spatial columns. With the standard boosts
`Lorentz.ISL2C.standardBoost`, the spin operators measure the canonical spin. The Pauli–Lubanski
operator is then the canonical spin carried from the rest frame to the four-momentum `k`.

The Pauli–Lubanski operator is symmetric, so its expectation values are real. It is orthogonal to
the four-momentum. Its Minkowski square is the constant `-(m c)² j (j + 1)`. This is the second
Casimir operator of the Poincaré group. The first is the square of the four-momentum, `(m c)²`.
Together they label the particle by its mass and spin, as in Wigner's classification.

## ii. Key results

- `Lorentz.ISL2C.pauliLubanskiOperator` : the Pauli–Lubanski operator along a spacetime index.
- `Lorentz.ISL2C.coeFn_pauliLubanskiOperator` : it applies the Pauli–Lubanski matrix at every
  four-momentum.
- `Lorentz.ISL2C.coeFn_pauliLubanskiOperator_eq_sum_spinOperator` : it is a combination of the
  spin operators.
- `Lorentz.ISL2C.isFormalAdjoint_pauliLubanskiOperator` : it is symmetric.
- `Lorentz.ISL2C.sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero` : it is orthogonal to
  the four-momentum.
- `Lorentz.ISL2C.sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator` : its
  square is `-(m c)² j (j + 1)`.

## iii. Table of contents

- A. The Pauli–Lubanski operator
- B. Symmetry, orthogonality to the four-momentum and the square

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (63), the
  canonical spin as the Pauli–Lubanski vector transformed back to the rest frame.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E63>. [ref: polyzou2012_spin]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, the quadratic Casimir operators of the Poincaré group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Pauli–Lubanski pseudovector, section Definition, its orthogonality to the
  four-momentum.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia, Pauli–Lubanski pseudovector, section Massive fields, its square `-m² s (s + 1)` for a
  massive particle of spin `s`.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}
  (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
  (L : StandardLorentzTransformation (restMomentum c m : Vector 3)) (n : ℕ)

/-!

## A. The Pauli–Lubanski operator

-/

/-- The Pauli–Lubanski operator along the spacetime index `μ` of a massive particle of spin `n / 2`.
The states are the square-integrable wave functions on the orbit of the rest momentum, for the
measure `ρ`. The operator applies the Pauli–Lubanski matrix along `μ` at each four-momentum `k` to
the spin state at `k`. Its domain is the states for which the result is still square
integrable. -/
def pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3) :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ →ₗ.[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ where
  domain :=
    { carrier := {f | MemLp (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (pauliLubanskiMatrix L n (k : Vector 3) μ) (f k)) 2 ρ}
      add_mem' {f g} hf hg := by
        refine (hf.add hg).ae_eq ?_
        filter_upwards [Lp.coeFn_add f g] with k hk
        rw [Pi.add_apply, hk, Pi.add_apply, map_add]
      zero_mem' := by
        refine (MemLp.zero (ε := EuclideanSpace ℂ (Fin (n + 1)))).ae_eq ?_
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ] with k hk
        rw [hk]
        exact (map_zero _).symm
      smul_mem' a f hf := by
        refine (hf.const_smul a).ae_eq ?_
        filter_upwards [Lp.coeFn_smul a f] with k hk
        rw [Pi.smul_apply, hk, Pi.smul_apply, map_smul] }
  toFun :=
    { toFun f := MemLp.toLp _ (f.2 : MemLp
        (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
          Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
            (pauliLubanskiMatrix L n (k : Vector 3) μ)
            ((f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k)) 2 ρ)
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) g] with k hk
        rw [Submodule.coe_add, hk, Pi.add_apply, Pi.add_apply, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply]
        refine (MemLp.toLp_congr _ (MemLp.const_smul (f.2 : MemLp
          (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
            Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
              (pauliLubanskiMatrix L n (k : Vector 3) μ)
              ((f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k)) 2 ρ) a) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [Lp.coeFn_smul a (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)] with k hk
        rw [Submodule.coe_smul, hk, Pi.smul_apply, Pi.smul_apply, map_smul] }

lemma mem_domain_pauliLubanskiOperator_iff (μ : Fin 1 ⊕ Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) :
    f ∈ (pauliLubanskiOperator ρ L n μ).domain ↔
      MemLp (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (pauliLubanskiMatrix L n (k : Vector 3) μ) (f k)) 2 ρ := Iff.rfl

/-- The Pauli–Lubanski operator applies the Pauli–Lubanski matrix to the spin state at almost every
four-momentum. -/
lemma coeFn_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3)
    (f : (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ f =ᵐ[ρ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix L n (k : Vector 3) μ)
        ((f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k) :=
  MemLp.coeFn_toLp ((mem_domain_pauliLubanskiOperator_iff ρ L n μ _).1 f.2)

/-- The Pauli–Lubanski operator of a massive particle is a combination of the spin operators. -/
lemma coeFn_pauliLubanskiOperator_eq_sum_spinOperator (μ : Fin 1 ⊕ Fin 3)
    (f : (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ f =ᵐ[ρ] fun k =>
      ∑ i, ((m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inr i) : ℝ) : ℂ) •
        spinOperator ρ n i f k := by
  filter_upwards [coeFn_pauliLubanskiOperator ρ L n μ f,
    ae_all_iff.2 fun i => coeFn_spinOperator ρ n i (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)]
    with k hk hS
  rw [hk, toEuclideanCLM_pauliLubanskiMatrix_apply]
  simp only [hS]

/-!

## B. Symmetry, orthogonality to the four-momentum and the square

-/

/-- The Pauli–Lubanski operator of a massive particle is symmetric. -/
lemma isFormalAdjoint_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanskiOperator ρ L n μ).IsFormalAdjoint (pauliLubanskiOperator ρ L n μ) := by
  intro f f'
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_pauliLubanskiOperator ρ L n μ f, coeFn_pauliLubanskiOperator ρ L n μ f']
    with k hk hk'
  rw [hk, hk']
  have h : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (pauliLubanskiMatrix L n (k : Vector 3) μ)) :=
    (isHermitian_pauliLubanskiMatrix L n (k : Vector 3) μ).isSelfAdjoint.map _
  exact h.isSymmetric _ _

/-- The Pauli–Lubanski operator of a massive particle is orthogonal to the four-momentum. -/
lemma sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ μ, f ∈ (pauliLubanskiOperator ρ L n μ).domain)
    (hf' : ∀ μ, pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩ ∈
      (fourMomentumOperator ρ (Vector.basis μ)).domain) :
    ∑ μ, fourMomentumOperator ρ (Vector.basis μ) ⟨_, hf' μ⟩ = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun μ =>
      fourMomentumOperator ρ (Vector.basis μ) ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => coeFn_fourMomentumOperator ρ _ ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => coeFn_pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ] with k hk hP hW h0
  rw [hk, h0, Finset.sum_apply, Pi.zero_apply]
  simp only [hP, hW, Vector.minkowskiProduct_basis_right]
  have h := congrArg (fun M => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M (f k))
    (sum_smul_pauliLubanskiMatrix_eq_zero L n k.2)
  simpa only [map_sum, map_smul, sum_apply, smul_apply, map_zero,
    _root_.zero_apply] using h

/-- The Minkowski square of the Pauli–Lubanski operator of a massive particle of spin `j = n / 2`
is `-(m c)² j (j + 1)`, with `m` its mass and `c` the speed of light. -/
lemma sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ μ, f ∈ (pauliLubanskiOperator ρ L n μ).domain)
    (hf' : ∀ μ, pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩ ∈ (pauliLubanskiOperator ρ L n μ).domain) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) • pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩ =
      (-((m * c.val : ℂ) ^ 2 * ((n / 2 : ℂ) * (n / 2 + 1)))) • f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun μ =>
      (minkowskiMatrix μ μ : ℂ) • pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => Lp.coeFn_smul (minkowskiMatrix μ μ : ℂ)
      (pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩),
    ae_all_iff.2 fun μ => coeFn_pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => coeFn_pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩,
    Lp.coeFn_smul (-((m * c.val : ℂ) ^ 2 * ((n / 2 : ℂ) * (n / 2 + 1)))) f]
    with k hk hs h2 h1 hq
  rw [hk, Finset.sum_apply, hq, Pi.smul_apply]
  simp only [hs, Pi.smul_apply, h2, h1]
  have h := congrArg (fun M => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M (f k))
    (sum_minkowskiMatrix_smul_pauliLubanskiMatrix_mul_self L n (k : Vector 3))
  simpa only [map_sum, map_smul, map_mul, sum_apply, smul_apply, mul_apply_eq_comp, map_one,
    one_apply_eq_self] using h

end Lorentz.ISL2C
