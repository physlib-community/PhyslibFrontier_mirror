/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.BohrRadius
/-!

# Contact density in hydrogen

## i. Overview

We take the Schrödinger probability density at the nucleus as input, not the density
of a relativistic Dirac spinor. In the Dirac labelling the S states have quantum number
`κ = -1`. Their principal quantum number is one more than the radial quantum number.
The formula applies to attractive coupling and physical bound states.

## ii. Key results

- `HydrogenAtom.contactDensity_neg_one_eq_zero_neg_one_div` : inverse cube scaling.

## iii. Table of contents

- A. Density at the nucleus

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (28)–(30), <https://arxiv.org/pdf/hep-ph/0002158#page=22> and
  <https://arxiv.org/pdf/hep-ph/0002158#page=23>. [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real

variable (H : HydrogenAtom 3)

/-!
## A. Density at the nucleus
-/

/-- The nonrelativistic contact density for radial quantum number `nᵣ` and Dirac
quantum number `κ` in hydrogen. -/
def contactDensity (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  if κ = -1 then 1 / (π * ((nᵣ + 1 : ℝ) * H.bohrRadius) ^ 3) else 0

/-- The S state density at the nucleus depends on the Bohr radius and principal quantum number. -/
lemma contactDensity_neg_one (nᵣ : ℕ) :
    H.contactDensity nᵣ (-1) = 1 / (π * ((nᵣ + 1 : ℝ) * H.bohrRadius) ^ 3) :=
  ite_eq_left rfl

/-- The nonrelativistic electron probability density at the nucleus vanishes for nonzero
orbital angular momentum. -/
lemma contactDensity_eq_zero_of_ne_neg_one (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ -1) :
    H.contactDensity nᵣ κ = 0 := ite_eq_right hκ

/-- For attractive coupling the nonrelativistic electron probability density at the nucleus
is positive exactly for S states. -/
lemma contactDensity_pos_iff (hk : 0 < H.k) (nᵣ : ℕ) (κ : ℤ) :
    0 < H.contactDensity nᵣ κ ↔ κ = -1 := by
  by_cases h : κ = -1
  · rw [h, contactDensity_neg_one, eq_self, iff_true]
    have ha := H.bohrRadius_pos hk
    positivity
  simp [contactDensity_eq_zero_of_ne_neg_one H _ h, h]

/-- The S state contact density scales inversely with the cube of the principal quantum number. -/
lemma contactDensity_neg_one_eq_zero_neg_one_div (nᵣ : ℕ) :
    H.contactDensity nᵣ (-1) = H.contactDensity 0 (-1) / (nᵣ + 1 : ℝ) ^ 3 := by
  rw [contactDensity_neg_one, contactDensity_neg_one, div_div, mul_pow]
  push_cast
  ring

end
end HydrogenAtom
end QuantumMechanics
