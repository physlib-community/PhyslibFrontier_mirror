/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.TwoPointFunction

/-!
# The Araki–Wyss two-point function
## i. Overview

Independent fermion modes contribute particle and hole terms to the Majorana correlation.
Their relative weights depend on the mean occupation of each mode.

## ii. Key results

- `arakiWyssTwoPointFunction` gives the correlation for diagonal occupations.

## iii. Table of contents

- A. Particle and hole contributions

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and
  Anticommutation Relations, section 10.2, Theorem 43,
  https://arxiv.org/pdf/math-ph/0511030#page=46. [ref: derezinski2006]
-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} (ρ : Fin n → Set.Icc (0 : ℝ) 1)

/-! ## A. Particle and hole contributions -/

/-- The Majorana two-point function for independent modes with mean occupations `ρ`.
Each mode contributes its vacuum contraction and its conjugate with complementary weights. -/
def arakiWyssTwoPointFunction (x y : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i, ((1 - ((ρ i : ℝ) : ℂ)) * (y i * conj (x i)) +
    ((ρ i : ℝ) : ℂ) * (x i * conj (y i)))

lemma arakiWyssTwoPointFunction_apply (x y : EuclideanSpace ℂ (Fin n)) :
    arakiWyssTwoPointFunction ρ x y =
      ∑ i, ((1 - ((ρ i : ℝ) : ℂ)) * (y i * conj (x i)) +
        ((ρ i : ℝ) : ℂ) * (x i * conj (y i))) := rfl

end QuantumMechanics.CARSystem
