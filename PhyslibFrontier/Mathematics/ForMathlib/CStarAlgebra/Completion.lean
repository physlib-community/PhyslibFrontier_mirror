/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Completion
/-!

# The completion of a pre-C*-algebra

## i. Overview

Algebras of observables are often given by generators and relations, with a norm in which they are
not yet complete. Adding the limits of Cauchy sequences of observables gives a C*-algebra.

This file proves that the completion of a normed *-algebra over `ℂ` whose norm satisfies the
C*-identity `‖a* a‖ = ‖a‖²` is a C*-algebra. Mathlib already makes the completion a normed algebra.
Here we extend the star to it, which is possible because the star is an isometry. We also extend
continuous *-homomorphisms into a C*-algebra.

## ii. Key results

- `UniformSpace.Completion.coe_star` : the star on the completion extends the original one.
- The instance `CStarAlgebra (UniformSpace.Completion A)`.
- `UniformSpace.Completion.coeStarAlgHom` : the inclusion in the completion, as a *-homomorphism.
- `UniformSpace.Completion.extensionStarAlgHom` : the extension of a continuous *-homomorphism.

## iii. Table of contents

- A. The star on the completion
- B. The C*-algebra structure
- C. Extension of *-homomorphisms

## iv. References

* Wikipedia contributors, Universal C*-algebra, section Alternative Approach (completion as the
  last step in building a C*-algebra from generators and relations).
  <https://en.wikipedia.org/wiki/Universal_C*-algebra#Alternative_Approach>.
  [ref: wikipedia_universal_c_star_algebra]

-/

@[expose] public noncomputable section

namespace UniformSpace.Completion

/-!

## A. The star on the completion

-/

section Star

variable {E : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]

instance : Star (Completion E) := ⟨Completion.map star⟩

@[simp, norm_cast]
lemma coe_star (a : E) : ((star a : E) : Completion E) = star (a : Completion E) :=
  (map_coe star_isometry.uniformContinuous a).symm

instance : ContinuousStar (Completion E) := ⟨continuous_map⟩

end Star

/-!

## B. The C*-algebra structure

-/

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

instance : StarRing (Completion A) where
  star_involutive a := by
    induction a using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => simp [← coe_star]
  star_mul a b := by
    induction a, b using induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => simp [← coe_star, ← coe_mul]
  star_add a b := by
    induction a, b using induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => simp [← coe_star, ← coe_add]

instance : CStarRing (Completion A) where
  norm_mul_self_le a := by
    induction a using induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a => rw [← coe_star, ← coe_mul, norm_coe, norm_coe, CStarRing.norm_star_mul_self]

variable [NormedAlgebra ℂ A] [StarModule ℂ A]

instance : StarModule ℂ (Completion A) where
  star_smul c a := by
    induction a using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => rw [← coe_smul, ← coe_star, ← coe_star, star_smul, coe_smul]

instance : NormedAlgebra ℂ (Completion A) where
  norm_smul_le := norm_smul_le

instance : CStarAlgebra (Completion A) where

/-!

## C. Extension of *-homomorphisms

-/

variable (A) in
/-- The inclusion of a pre-C*-algebra in its completion, as a *-homomorphism. -/
def coeStarAlgHom : A →⋆ₐ[ℂ] Completion A where
  toRingHom := coeRingHom
  commutes' c := (algebraMap_def A ℂ c).symm
  map_star' := coe_star

omit [StarModule ℂ A] in
@[simp]
lemma coeStarAlgHom_apply (a : A) : coeStarAlgHom A a = (a : Completion A) := rfl

variable {B : Type*} [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) (hf : Continuous f)

omit [CStarRing A] [StarModule ℂ A] in
lemma extensionHom_coe_starAlgHom (a : A) :
    extensionHom (f : A →+* B) hf (a : Completion A) = f a :=
  extensionHom_coe (f : A →+* B) hf a

/-- The extension of a continuous *-homomorphism into a C*-algebra to the completion. -/
def extensionStarAlgHom : Completion A →⋆ₐ[ℂ] B where
  toRingHom := extensionHom (f : A →+* B) hf
  commutes' c := by
    rw [algebraMap_def]
    exact (extensionHom_coe_starAlgHom f hf _).trans (AlgHomClass.commutes f c)
  map_star' a := by
    have hc : Continuous (extensionHom (f : A →+* B) hf) := continuous_extension
    induction a using induction_on with
    | hp => exact isClosed_eq (hc.comp continuous_star) (continuous_star.comp hc)
    | ih a =>
      rw [← coe_star]
      exact (extensionHom_coe_starAlgHom f hf _).trans
        ((map_star f a).trans (congrArg star (extensionHom_coe_starAlgHom f hf a).symm))

omit [StarModule ℂ A] in
@[simp]
lemma extensionStarAlgHom_coe (a : A) : extensionStarAlgHom f hf (a : Completion A) = f a :=
  extensionHom_coe_starAlgHom f hf a

end UniformSpace.Completion
