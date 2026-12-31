/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.ConstantBoundaryState
/-!

# Griffiths–Kelly–Sherman inequalities for the Ising model

## i. Overview

In a ferromagnet with plus boundary conditions every product of spins has a non-negative
expectation value. Any two such products have non-negative covariance, even though a product
of spins need not be increasing in the spins. Both inequalities persist in the plus state.
Sites may occur more than once in a product, so the two observables can overlap freely.

The second inequality also controls changes in temperature. With plus boundary spins,
raising the inverse temperature cannot decrease a spin correlation. For a single site this
says that the spontaneous magnetisation is non-decreasing in inverse temperature.

## ii. Key results

- `IsingModel.griffiths_kelly_sherman_first` : non-negative spin correlations.
- `IsingModel.griffiths_kelly_sherman_second` : non-negative covariance of spin products.

## iii. Table of contents

- A. Products of spins
- B. The first inequality
- C. The second inequality
- D. The plus state
- E. Increasing the inverse temperature

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [equation (4)](https://arxiv.org/html/math/9905031#S2.E4) for the finite-volume Gibbs weights.
  [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin CanonicalEnsemble Filter

variable {V : Type} [DecidableEq V] (I : IsingModel V) (Λ : Finset V)
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. Products of spins -/

local notation "S" σ:max => withBoundaryCondition (Λ := Λ) σ (fun _ => up)

variable {Λ} in
/-- The spin flip at precisely those sites where the relative spin is down. -/
private def relativeFlip (ρ : Λ → IsingSpin) : Equiv.Perm (Λ → IsingSpin) :=
  Function.Involutive.toPerm (fun σ x => if ρ x = up then σ x else -σ x) (by
    intro σ
    funext x
    by_cases h : ρ x = up <;> simp [h])

variable {Λ} in
omit [DecidableEq V] in
private lemma relativeFlip_apply (ρ σ : Λ → IsingSpin) (x : Λ) :
    relativeFlip ρ σ x = if ρ x = up then σ x else -σ x := rfl

omit [DecidableEq V] in
private lemma relativeFlip_comm (σ ρ : Λ → IsingSpin) :
    relativeFlip σ ρ = relativeFlip ρ σ := by
  funext x
  rw [relativeFlip_apply, relativeFlip_apply]
  cases σ x <;> cases ρ x <;> simp

variable {Λ} in
private lemma toReal_relativeFlip (ρ σ : Λ → IsingSpin) (x : V) :
    ((S (relativeFlip ρ σ)) x).toReal = ((S ρ) x).toReal * ((S σ) x).toReal := by
  by_cases hx : x ∈ Λ
  · simp only [withBoundaryCondition_apply_of_mem _ _ hx, relativeFlip_apply]
    cases ρ ⟨x, hx⟩ <;> simp
  · simp [withBoundaryCondition_apply_of_notMem _ _ hx]

variable {Λ} in
private lemma spinProduct_relativeFlip (ρ σ : Λ → IsingSpin) (A : List V) :
    (spinProduct A).1 (S (relativeFlip ρ σ)) =
      (spinProduct A).1 (S ρ) * (spinProduct A).1 (S σ) := by
  induction A with
  | nil => simp
  | cons x A ih =>
    rw [spinProduct_cons, spinProduct_cons, spinProduct_cons, toReal_relativeFlip, ih]
    ring

private lemma sum_spinProduct_nonneg (A : List V) :
    0 ≤ ∑ σ : Λ → IsingSpin, (spinProduct A).1 (S σ) := by
  by_cases h : ∀ ρ : Λ → IsingSpin, 0 ≤ (spinProduct A).1 (S ρ)
  · exact Finset.sum_nonneg fun σ _ => h σ
  push Not at h
  obtain ⟨ρ, hρ⟩ := h
  have he := Equiv.sum_comp (relativeFlip ρ) (fun σ => (spinProduct A).1 (S σ))
  simp only [spinProduct_relativeFlip, ← Finset.mul_sum] at he
  by_contra! hn
  linarith [mul_pos_of_neg_of_neg hρ hn]

/-! ## B. The first inequality -/

private lemma sum_mul_exp_spinProduct_nonneg (hJ : 0 ≤ I.coupling) (c : Sym2 V → ℝ)
    (w : (Λ → IsingSpin) → ℝ)
    (hw₀ : ∀ B : List V, 0 ≤ ∑ σ : Λ → IsingSpin, w σ * (spinProduct B).1 (S σ))
    (hc : ∀ e, 0 ≤ c e) (E : Finset (Sym2 V)) (A : List V) :
    0 ≤ ∑ σ : Λ → IsingSpin,
      w σ * Real.exp (∑ e ∈ E, -c e * I.bondEnergy (S σ) e) * (spinProduct A).1 (S σ) := by
  induction E using Finset.induction_on generalizing A with
  | empty => simpa using hw₀ A
  | @insert e E he ih =>
    induction e using Sym2.ind with
    | _ x y =>
      let a := c s(x, y) * I.coupling
      let b := (Real.exp a + Real.exp (-a)) / 2
      let d := (Real.exp a - Real.exp (-a)) / 2
      have ha : 0 ≤ a := mul_nonneg (hc _) hJ
      have hb : 0 ≤ b := by unfold b; positivity
      have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        (by norm_num)
      have hw (τ : V → IsingSpin) : Real.exp (-c s(x, y) * I.bondEnergy τ s(x, y)) =
          b + d * ((τ x).toReal * (τ y).toReal) := by
        rw [bondEnergy_mk]
        dsimp [b, d, a]
        cases τ x <;> cases τ y <;> simp <;> ring_nf
      refine le_trans (add_nonneg (mul_nonneg hb (ih A)) (mul_nonneg hd (ih (x :: y :: A))))
        (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_insert he, Real.exp_add, hw, spinProduct_cons, spinProduct_cons]
      ring

private lemma sum_exp_spinProduct_nonneg (hJ : 0 ≤ I.coupling) (c : Sym2 V → ℝ)
    (hc : ∀ e, 0 ≤ c e) (E : Finset (Sym2 V)) (A : List V) :
    0 ≤ ∑ σ : Λ → IsingSpin,
      Real.exp (∑ e ∈ E, -c e * I.bondEnergy (S σ) e) * (spinProduct A).1 (S σ) := by
  simpa using I.sum_mul_exp_spinProduct_nonneg Λ hJ c (fun _ => 1)
    (fun B => by simpa using sum_spinProduct_nonneg Λ B) hc E A

/-- With plus boundary conditions every spin product in a finite Ising ferromagnet has
non-negative expectation. -/
lemma griffiths_kelly_sherman_first (hJ : 0 ≤ I.coupling) (A : List V) :
    0 ≤ I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1 := by
  simp only [expectationValue_eq_sum, canonicalEnsemble_probability, div_mul_eq_mul_div,
    ← Finset.sum_div, energy_eq_sum, Finset.mul_sum]
  exact div_nonneg (I.sum_exp_spinProduct_nonneg Λ hJ (fun _ => T.β kB)
    (fun _ => (T.β kB).coe_nonneg) _ A) (mathematicalPartitionFunction_nonneg kB _ T)

/-! ## C. The second inequality -/

local notation "p" => probability kB (canonicalEnsemble I Λ (fun _ => up)) T

private lemma probability_mul_relativeFlip (ρ : Λ → IsingSpin) :
    ∃ c : Sym2 V → ℝ, (∀ e, 0 ≤ c e) ∧ ∀ σ : Λ → IsingSpin,
      p σ * p (relativeFlip ρ σ) =
        Real.exp (∑ e ∈ I.bonds Λ, -c e * I.bondEnergy (S σ) e) /
          (I.canonicalEnsemble Λ (fun _ => up)).mathematicalPartitionFunction kB T ^ 2 := by
  let c : Sym2 V → ℝ := Sym2.lift ⟨fun x y =>
    (T.β kB : ℝ) * (1 + ((S ρ) x).toReal * ((S ρ) y).toReal),
    fun x y => by dsimp; ring⟩
  have hc (x y : V) : c s(x, y) =
      (T.β kB : ℝ) * (1 + ((S ρ) x).toReal * ((S ρ) y).toReal) := rfl
  refine ⟨c, ?_, fun σ => ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      rw [hc]
      refine mul_nonneg (T.β kB).coe_nonneg ?_
      cases (S ρ) x <;> cases (S ρ) y <;> norm_num
  rw [canonicalEnsemble_probability, canonicalEnsemble_probability, div_mul_div_comm,
    ← Real.exp_add, sq, energy_eq_sum, energy_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind
  rw [hc, bondEnergy_mk, bondEnergy_mk, toReal_relativeFlip, toReal_relativeFlip]
  ring

private lemma sum_probability_mul_relativeFlip_nonneg (hJ : 0 ≤ I.coupling)
    (ρ : Λ → IsingSpin) (A : List V) :
    0 ≤ ∑ σ : Λ → IsingSpin, p σ * p (relativeFlip ρ σ) * (spinProduct A).1 (S σ) := by
  obtain ⟨c, hc, he⟩ := I.probability_mul_relativeFlip Λ kB T ρ
  simp only [he, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_nonneg (I.sum_exp_spinProduct_nonneg Λ hJ c hc _ A) (sq_nonneg _)

private lemma expectationValue_sub_mul_eq_sum (A B : List V) :
    I.expectationValue Λ (fun _ => up) kB T (spinProduct (A ++ B)).1 -
      I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1 *
        I.expectationValue Λ (fun _ => up) kB T (spinProduct B).1 =
      ∑ ρ : Λ → IsingSpin, (1 - (spinProduct B).1 (S ρ)) *
        ∑ σ : Λ → IsingSpin,
          p σ * p (relativeFlip ρ σ) * (spinProduct (A ++ B)).1 (S σ) := by
  simp only [expectationValue_eq_sum]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun ρ σ => (1 - (spinProduct B).1 (S ρ)) *
    (p σ * p (relativeFlip ρ σ) * (spinProduct (A ++ B)).1 (S σ)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs => lhs; rw [← one_mul (p σ * _), ← sum_probability_eq_one kB
    (I.canonicalEnsemble Λ (fun _ => up)) T, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp (relativeFlip σ)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [relativeFlip_comm Λ σ ρ, spinProduct_relativeFlip, spinProduct_append]
  ring

/-- With plus boundary conditions any two spin products in a finite Ising ferromagnet have
non-negative covariance. -/
lemma griffiths_kelly_sherman_second (hJ : 0 ≤ I.coupling) (A B : List V) :
    I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1 *
      I.expectationValue Λ (fun _ => up) kB T (spinProduct B).1 ≤
        I.expectationValue Λ (fun _ => up) kB T (spinProduct (A ++ B)).1 := by
  rw [← sub_nonneg, expectationValue_sub_mul_eq_sum]
  refine Finset.sum_nonneg fun ρ _ => mul_nonneg (sub_nonneg.mpr ?_)
    (I.sum_probability_mul_relativeFlip_nonneg Λ kB T hJ ρ _)
  exact (le_abs_self _).trans_eq (abs_spinProduct B _)

/-! ## D. The plus state -/

variable {I}

/-- Every spin product has non-negative expectation in the plus state of an Ising ferromagnet. -/
lemma constantBoundaryState_up_spinProduct_nonneg (hJ : 0 ≤ I.coupling) (A : List V) :
    0 ≤ constantBoundaryState hJ kB T up (spinProduct A) :=
  ge_of_tendsto' (tendsto_expectationValue_constantBoundaryState hJ kB T up (spinProduct A))
    fun Λ => I.griffiths_kelly_sherman_first Λ kB T hJ A

/-- Any two spin products have non-negative covariance in the plus state of an Ising
ferromagnet. -/
lemma constantBoundaryState_up_spinProduct_mul_le (hJ : 0 ≤ I.coupling) (A B : List V) :
    constantBoundaryState hJ kB T up (spinProduct A) *
      constantBoundaryState hJ kB T up (spinProduct B) ≤
      constantBoundaryState hJ kB T up (spinProduct (A ++ B)) :=
  le_of_tendsto_of_tendsto'
    ((tendsto_expectationValue_constantBoundaryState hJ kB T up (spinProduct A)).mul
      (tendsto_expectationValue_constantBoundaryState hJ kB T up (spinProduct B)))
    (tendsto_expectationValue_constantBoundaryState hJ kB T up (spinProduct (A ++ B)))
    fun Λ => I.griffiths_kelly_sherman_second Λ kB T hJ A B

/-! ## E. Increasing the inverse temperature -/

variable (I)

private lemma sum_exp_mul_sub_expectationValue (A B : List V) :
    ∑ σ : Λ → IsingSpin, (Real.exp (-T.β kB * I.energy Λ (S σ)) *
        ((spinProduct A).1 (S σ) - I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1)) *
          (spinProduct B).1 (S σ) =
      (I.canonicalEnsemble Λ (fun _ => up)).mathematicalPartitionFunction kB T *
        (I.expectationValue Λ (fun _ => up) kB T (spinProduct (A ++ B)).1 -
          I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1 *
            I.expectationValue Λ (fun _ => up) kB T (spinProduct B).1) := by
  have hz := mathematicalPartitionFunction_pos_finite kB (I.canonicalEnsemble Λ fun _ => up) T
  simp only [expectationValue_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [spinProduct_append, canonicalEnsemble_probability]
  field_simp

/-- With plus boundary conditions the expectation of any spin product in a finite Ising
ferromagnet is non-decreasing in inverse temperature.
At zero temperature the inverse temperature is set to zero. -/
lemma expectationValue_up_spinProduct_mono_β (hJ : 0 ≤ I.coupling) (T' : Temperature)
    (hT : T.β kB ≤ T'.β kB) (A : List V) :
    I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1 ≤
      I.expectationValue Λ (fun _ => up) kB T' (spinProduct A).1 := by
  set m := I.expectationValue Λ (fun _ => up) kB T (spinProduct A).1
  let w := fun σ : Λ → IsingSpin =>
    Real.exp (-T.β kB * I.energy Λ (S σ)) * ((spinProduct A).1 (S σ) - m)
  have hw (B : List V) : 0 ≤ ∑ σ : Λ → IsingSpin, w σ * (spinProduct B).1 (S σ) := by
    dsimp [w, m]
    rw [sum_exp_mul_sub_expectationValue]
    exact mul_nonneg (mathematicalPartitionFunction_nonneg kB _ T)
      (sub_nonneg.mpr (I.griffiths_kelly_sherman_second Λ kB T hJ A B))
  let c := fun _ : Sym2 V => (T'.β kB : ℝ) - T.β kB
  have hc : ∀ e, 0 ≤ c e := fun _ => sub_nonneg.mpr hT
  have h := I.sum_mul_exp_spinProduct_nonneg Λ hJ c w hw hc (I.bonds Λ) []
  rw [← sub_nonneg, ← I.expectationValue_const Λ (fun _ => up) kB T' m]
  rw [← map_sub, expectationValue_eq_sum]
  simp only [canonicalEnsemble_probability, div_mul_eq_mul_div, ← Finset.sum_div]
  refine div_nonneg (h.trans_eq (Finset.sum_congr rfl fun σ _ => ?_))
    (mathematicalPartitionFunction_nonneg kB _ T')
  simp only [spinProduct_nil, OneMemClass.coe_one, Pi.one_apply, mul_one, Pi.sub_apply, w, c,
    ← Finset.mul_sum, ← energy_eq_sum]
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

variable {I}

/-- The expectation of any spin product in the plus state of an Ising ferromagnet is
non-decreasing in inverse temperature.
At zero temperature the inverse temperature is set to zero. -/
lemma constantBoundaryState_up_spinProduct_mono_β (hJ : 0 ≤ I.coupling) (T' : Temperature)
    (hT : T.β kB ≤ T'.β kB) (A : List V) :
    constantBoundaryState hJ kB T up (spinProduct A) ≤
      constantBoundaryState hJ kB T' up (spinProduct A) :=
  le_of_tendsto_of_tendsto'
    (tendsto_expectationValue_constantBoundaryState hJ kB T up (spinProduct A))
    (tendsto_expectationValue_constantBoundaryState hJ kB T' up (spinProduct A))
    fun Λ => I.expectationValue_up_spinProduct_mono_β Λ kB T hJ T' hT A

end Physlib.CondensedMatter.IsingModel
