/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.RingQuot
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import PhyslibFrontier.QuantumMechanics.CARSystem.UniversalSeminorm
/-!

# Polynomials in Majorana fields modulo universal identities

## i. Overview

Two field polynomials describe the same element of the universal CAR algebra if their
values agree in every realization of the canonical anticommutation relations (CAR).
We impose exactly these identities before completion. This removes precisely the
polynomials of universal seminorm zero, without choosing a preferred representation.
As in `CARSystem.universalSeminorm`, target C*-algebras range over `Type`.

## ii. Key results

- `PolynomialCARAlgebra.mk_eq_mk_iff` : equality modulo the universal seminorm.
- `PolynomialCARAlgebra.star_mk` : the adjoint of a class is the class of the adjoint polynomial.
- `PolynomialCARAlgebra.carSystem` : the canonical Majorana fields in the quotient.
- `PolynomialCARAlgebra.existsUnique_lift` : each CAR system in a unital C*-algebra
  determines a unique unital *-homomorphism on field polynomials.
- `PolynomialCARAlgebra.universalNorm` : the supremum of the norms of a polynomial class over all
  realizations of the CAR.
- `PolynomialCARAlgebra.norm_mk` : the universal seminorm becomes a norm on the quotient.
- `PolynomialCARAlgebra.norm_lift_le` : evaluation in a CAR system does not increase the norm.

## iii. Table of contents

- A. Equality in every realization
- B. Adjoint and canonical fields
- C. Evaluation as a *-homomorphism
- D. The universal norm

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1, equation (26) (self-adjoint fields),
  https://arxiv.org/pdf/math-ph/0511030#page=14. [ref: derezinski2006]
* Wikipedia contributors, Universal C*-algebra, section Alternative Approach (the quotient of the
  polynomials in the generators by those of universal seminorm zero).
  <https://en.wikipedia.org/wiki/Universal_C*-algebra#Alternative_Approach>.
  [ref: wikipedia_universal_c_star_algebra]
* Wikipedia contributors, Majorana fermion, section Theory, which credits the concept to Majorana
  (1937). <https://en.wikipedia.org/wiki/Majorana_fermion#Theory>.
  [ref: wikipedia_majorana_fermion]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.PolynomialCARAlgebra

open FreeAlgebra CARSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-!

## A. Equality in every realization

-/

/-- Agreement of two field polynomials in all CAR systems in unital C*-algebras.
We quotient by this relation to form `PolynomialCARAlgebra`, the algebraic stage of the
universal CAR C*-algebra. This identifies exactly those polynomials whose difference
has universal seminorm zero. -/
def EvaluationAgreement (p q : FreeAlgebra ℂ V) : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (B : CARSystem (innerₗ V) A),
    FreeAlgebra.lift ℂ (fun x => B x) p = FreeAlgebra.lift ℂ (fun x => B x) q

/-- Field polynomials that agree in every realization have adjoints that agree in every
realization. -/
lemma EvaluationAgreement.unop_conjStar {p q : FreeAlgebra ℂ V} (h : EvaluationAgreement p q) :
    EvaluationAgreement (conjStar p).unop (conjStar q).unop := fun D _ S => by
  rw [lift_conjStar, lift_conjStar, h D S]

/-- Complex polynomials in Majorana fields modulo identities common to all realizations.
This is the algebraic stage of the universal CAR C*-algebra construction. -/
def _root_.QuantumMechanics.PolynomialCARAlgebra (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Type _ := RingQuot (EvaluationAgreement (V := V))

instance : Ring (PolynomialCARAlgebra V) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra ℂ (PolynomialCARAlgebra V) := inferInstanceAs (Algebra ℂ (RingQuot _))

/-- The class of a formal field polynomial. -/
def mk : FreeAlgebra ℂ V →ₐ[ℂ] PolynomialCARAlgebra V :=
  RingQuot.mkAlgHom ℂ EvaluationAgreement

lemma mk_surjective : Function.Surjective (mk (V := V)) :=
  RingQuot.mkAlgHom_surjective ℂ EvaluationAgreement

variable {A : Type} [CStarAlgebra A] (B : CARSystem (innerₗ V) A)

/-- Substitution of a given system of Majorana fields into polynomial classes. -/
def liftAlgHom : PolynomialCARAlgebra V →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun x => B x, fun _ _ h => h A B⟩

@[simp]
lemma liftAlgHom_mk (p : FreeAlgebra ℂ V) :
    liftAlgHom B (mk p) = FreeAlgebra.lift ℂ (fun x => B x) p :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- Realizations jointly distinguish polynomial classes. -/
lemma ext {a b : PolynomialCARAlgebra V}
    (h : ∀ (D : Type) [CStarAlgebra D] (S : CARSystem (innerₗ V) D),
      liftAlgHom S a = liftAlgHom S b) : a = b := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  obtain ⟨q, rfl⟩ := mk_surjective b
  have hr : EvaluationAgreement p q := fun D _ S => by simpa using h D S
  exact RingQuot.mkAlgHom_rel ℂ hr

/-- The quotient identifies precisely the pairs at universal seminorm distance zero. -/
lemma mk_eq_mk_iff (p q : FreeAlgebra ℂ V) :
    mk p = mk q ↔ universalSeminorm V (p - q) = 0 := by
  conv_rhs => rw [le_antisymm_iff, and_iff_left (apply_nonneg _ _),
    universalSeminorm_le_iff _ le_rfl]
  constructor
  · intro h D _ S
    simpa [sub_eq_zero] using congrArg (liftAlgHom S) h
  · intro h
    apply ext
    intro D _ S
    simpa [sub_eq_zero] using h D S

/-!

## B. Adjoint and canonical fields

-/

/-- The adjoint of a polynomial class is the class of the adjoint of a representative. It does not
depend on the representative, by `EvaluationAgreement.unop_conjStar`. -/
instance : Star (PolynomialCARAlgebra V) where
  star a := (RingQuot.lift ⟨(RingHom.op (mk (V := V) : FreeAlgebra ℂ V →+* _)).comp conjStar,
    fun _ _ h => congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℂ h.unop_conjStar)⟩ a).unop

/-- The adjoint of the class of a field polynomial is the class of the polynomial with the order
of the fields reversed and the coefficients conjugated. -/
lemma star_mk (p : FreeAlgebra ℂ V) : star (mk p) = mk (conjStar p).unop := by
  rw [show mk p = RingQuot.mkRingHom EvaluationAgreement p from
    DFunLike.congr_fun (RingQuot.mkAlgHom_coe ℂ EvaluationAgreement) p]
  exact congrArg MulOpposite.unop (RingQuot.lift_mkRingHom_apply _ _ p)

@[simp]
lemma liftAlgHom_star (a : PolynomialCARAlgebra V) :
    liftAlgHom B (star a) = star (liftAlgHom B a) := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [star_mk, liftAlgHom_mk, liftAlgHom_mk, lift_conjStar]

instance : StarRing (PolynomialCARAlgebra V) where
  star_involutive a := by apply ext; intros; simp
  star_mul a b := by apply ext; intros; simp
  star_add a b := by apply ext; intros; simp

instance : StarModule ℂ (PolynomialCARAlgebra V) where
  star_smul c a := by apply ext; intros; simp

variable (V) in
/-- The classes of the individual fields satisfy the CAR since every realization does. -/
def carSystem : CARSystem (innerₗ V) (PolynomialCARAlgebra V) where
  toLinearMap :=
    { toFun x := mk (ι ℂ x)
      map_add' x y := by apply ext; intros; simp
      map_smul' r x := by apply ext; intros; simp [← Complex.coe_smul] }
  star_apply' x := by apply ext; intros; simp
  anticommutation_relation' x y := by apply ext; intros; simp [anticommutation_relation]

/-!

## C. Evaluation as a *-homomorphism

-/

/-- Evaluation preserves the adjoint as well as products and complex linear combinations. -/
def lift : PolynomialCARAlgebra V →⋆ₐ[ℂ] A where
  toAlgHom := liftAlgHom B
  map_star' := liftAlgHom_star B

@[simp]
lemma lift_carSystem (x : V) : lift B (carSystem V x) = B x := by
  simp [lift, carSystem]

/-- Prescribing the Majorana fields fixes the image of every polynomial, even before
completing the algebra in the universal norm. -/
lemma existsUnique_lift :
    ∃! π : PolynomialCARAlgebra V →⋆ₐ[ℂ] A, ∀ x, π (carSystem V x) = B x := by
  refine ⟨lift B, lift_carSystem B, fun π h => ?_⟩
  ext a
  obtain ⟨p, rfl⟩ := mk_surjective a
  induction p using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHomClass.commutes]
  | grade1 x => exact (h x).trans (lift_carSystem B x).symm
  | mul p q hp hq => simp [hp, hq]
  | add p q hp hq => simp [hp, hq]

/-!

## D. The universal norm

-/

/-- The universal norm of a polynomial class, the supremum of the norms of its values in all CAR
systems in unital C*-algebras. -/
def universalNorm (a : PolynomialCARAlgebra V) : ℝ :=
  ⨆ i : Σ (A : Type) (_ : CStarAlgebra A), CARSystem (innerₗ V) A,
    letI := i.2.1; ‖liftAlgHom i.2.2 a‖

/-- The universal norm of the class of a field polynomial is the universal seminorm of the
polynomial. -/
lemma universalNorm_mk (p : FreeAlgebra ℂ V) : universalNorm (mk p) = universalSeminorm V p := by
  rw [universalNorm, universalSeminorm_apply]
  exact iSup_congr fun i => by let := i.2.1; exact congrArg norm (liftAlgHom_mk i.2.2 p)

/-- The universal norm is a norm on polynomial classes, because classes agree exactly when their
universal seminorm distance vanishes. -/
instance : NormedRing (PolynomialCARAlgebra V) :=
  RingNorm.toNormedRing
    { toFun := universalNorm
      map_zero' := by rw [← map_zero mk, universalNorm_mk, map_zero]
      add_le' a b := by
        obtain ⟨p, rfl⟩ := mk_surjective a
        obtain ⟨q, rfl⟩ := mk_surjective b
        simpa only [← map_add, universalNorm_mk] using map_add_le_add _ p q
      neg' a := by
        obtain ⟨p, rfl⟩ := mk_surjective a
        simp only [← map_neg, universalNorm_mk, map_neg_eq_map]
      mul_le' a b := by
        obtain ⟨p, rfl⟩ := mk_surjective a
        obtain ⟨q, rfl⟩ := mk_surjective b
        simpa only [← map_mul, universalNorm_mk] using universalSeminorm_mul_le p q
      eq_zero_of_map_eq_zero' a h := by
        obtain ⟨p, rfl⟩ := mk_surjective a
        rw [universalNorm_mk] at h
        simpa using (mk_eq_mk_iff p 0).2 (by simpa using h) }

/-- The norm of a polynomial class is its universal norm. -/
lemma norm_eq_universalNorm (a : PolynomialCARAlgebra V) : ‖a‖ = universalNorm a := rfl

/-- The norm of a polynomial class is the supremum of the norms of the polynomial over all
realizations of the CAR. -/
@[simp]
lemma norm_mk (p : FreeAlgebra ℂ V) : ‖mk p‖ = universalSeminorm V p :=
  universalNorm_mk p

instance : NormedAlgebra ℂ (PolynomialCARAlgebra V) where
  norm_smul_le c a := by
    obtain ⟨p, rfl⟩ := mk_surjective a
    rw [← map_smul, norm_mk, norm_mk, map_smul_eq_mul]

instance : CStarRing (PolynomialCARAlgebra V) where
  norm_mul_self_le a := by
    obtain ⟨p, rfl⟩ := mk_surjective a
    rw [star_mk, ← map_mul, norm_mk, norm_mk, universalSeminorm_conjStar_mul_self, sq]

/-- No realization of the CAR gives a polynomial a norm larger than its universal norm. -/
lemma norm_lift_le (a : PolynomialCARAlgebra V) : ‖lift B a‖ ≤ ‖a‖ := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  simpa [lift] using norm_lift_le_universalSeminorm p B

lemma continuous_lift : Continuous (lift B) :=
  AddMonoidHomClass.continuous_of_bound (lift B) 1 (by simpa using norm_lift_le B)

end QuantumMechanics.PolynomialCARAlgebra
