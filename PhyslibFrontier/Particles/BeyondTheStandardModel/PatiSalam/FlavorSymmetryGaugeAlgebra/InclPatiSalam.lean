/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.Diagonal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FlavorSymmetryGaugeAlgebra.Basic
/-!

# The Pati–Salam gauge algebra inside `su(4) ⊕ su(2)^⊕4`

## i. Overview

The algebra `su(4) ⊕ su(2)^⊕4` of two Pati–Salam generations adds two flavor `su(2)`s to the
Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)`. The Pati–Salam gauge algebra is the subalgebra
of generators with no flavor component. Its generators do not mix the two generations.

## ii. Key results

- `PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam` : the embedding of the Pati–Salam gauge
  algebra in `su(4) ⊕ su(2)^⊕4`.
- `PatiSalam.FlavorSymmetryGaugeAlgebra.injective_inclPatiSalam` : the embedding is injective.
- `PatiSalam.FlavorSymmetryGaugeAlgebra.not_surjective_inclPatiSalam` : the embedding is not onto.

## iii. Table of contents

- A. The embedding of the Pati–Salam gauge algebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  a flavor symmetry `su(2)^⊕2` is added to the Pati–Salam algebra for two generations,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The embedding of the Pati–Salam gauge algebra

-/

/-- The embedding of the Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` in the algebra
  `su(4) ⊕ su(2)^⊕4` of two generations with a flavor symmetry. A Pati–Salam generator keeps its
  color, left-handed and right-handed components, and has no flavor component. -/
noncomputable def FlavorSymmetryGaugeAlgebra.inclPatiSalam :
    GaugeAlgebra →ₗ⁅ℝ⁆ FlavorSymmetryGaugeAlgebra :=
  (LieHom.fst ℝ _ _).prod <| ((LieHom.fst ℝ _ _).comp (LieHom.snd ℝ _ _)).prod <|
    (0 : GaugeAlgebra →ₗ⁅ℝ⁆ SULieAlgebra 2 ℂ).prod <|
      ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _)).prod 0

/-- The Pati–Salam generator with color component `X`, left-handed component `W` and right-handed
  component `V` is the generator `(X, W, 0, V, 0)` of `su(4) ⊕ su(2)^⊕4`. -/
@[simp]
lemma FlavorSymmetryGaugeAlgebra.inclPatiSalam_apply (X : SULieAlgebra 4 ℂ)
    (W V : SULieAlgebra 2 ℂ) :
    FlavorSymmetryGaugeAlgebra.inclPatiSalam (X, W, V) = (X, W, 0, V, 0) := rfl

/-- Different Pati–Salam generators are different generators of `su(4) ⊕ su(2)^⊕4`, so the
  Pati–Salam gauge algebra is a subalgebra of it. -/
lemma FlavorSymmetryGaugeAlgebra.injective_inclPatiSalam :
    Function.Injective FlavorSymmetryGaugeAlgebra.inclPatiSalam := by
  rintro ⟨X, W, V⟩ ⟨X', W', V'⟩ h
  simp only [FlavorSymmetryGaugeAlgebra.inclPatiSalam_apply, Prod.mk.injEq] at h
  rw [h.1, h.2.1, h.2.2.2.1]

/-- The Pati–Salam gauge algebra is not all of `su(4) ⊕ su(2)^⊕4`. A flavor generator, which
  mixes the two generations, is not a Pati–Salam generator. -/
lemma FlavorSymmetryGaugeAlgebra.not_surjective_inclPatiSalam :
    ¬ Function.Surjective FlavorSymmetryGaugeAlgebra.inclPatiSalam := by
  intro h
  set Y : SULieAlgebra 2 ℂ := SULieAlgebra.diagonal ![1, -1] (by simp)
  obtain ⟨⟨X, W, V⟩, ha⟩ := h (0, 0, Y, 0, 0)
  have h2 := congrArg (fun y : FlavorSymmetryGaugeAlgebra => y.2.2.1.1 0 0) ha
  simp [Y] at h2

end PatiSalam
