/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.Diagonal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ColorFlavorGaugeAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.TensorProduct
/-!

# The Pati–Salam gauge algebra inside `su(12) ⊕ su(2) ⊕ su(2)`

## i. Overview

Each of the twelve colors of `su(12) ⊕ su(2) ⊕ su(2)` is one of the four Pati–Salam colors in one
of the three generations. A generator of the Pati–Salam color algebra `su(4)` acts on the four
colors of each generation alike, and does not change the generation. This is the embedding
`su(4) ⊕ su(3) ⊂ su(12)` of Allanach, Gripaios and Tooby-Smith, restricted to `su(4)`. The `su(3)`
is a flavor symmetry, which rotates the three generations into each other.

With the two weak `su(2)`s unchanged, this embeds the Pati–Salam gauge algebra
`su(4) ⊕ su(2) ⊕ su(2)` in `su(12) ⊕ su(2) ⊕ su(2)`. The embedding is not onto, since the flavor
generators are not Pati–Salam generators.

## ii. Key results

- `PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam` : the embedding of the Pati–Salam gauge
  algebra in `su(12) ⊕ su(2) ⊕ su(2)`.
- `PatiSalam.ColorFlavorGaugeAlgebra.injective_inclPatiSalam` : the embedding is injective.
- `PatiSalam.ColorFlavorGaugeAlgebra.not_surjective_inclPatiSalam` : the embedding is not onto.

## iii. Table of contents

- A. The embedding of the Pati–Salam gauge algebra
- B. The embedding is injective and not onto

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the algebra `su(4N) ⊕ su(2)^⊕2` relies on the embedding `su(4) ⊕ su(N) ⊂ su(4N)`,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The embedding of the Pati–Salam gauge algebra

The embedding `su(4) ⊕ su(3) ⊂ su(12)` is the bifundamental `(4, 3)`, the tensor product of the
defining representations of `su(4)` and `su(3)`.

-/

/-- The embedding of the Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` in the algebra
  `su(12) ⊕ su(2) ⊕ su(2)` of three generations. A Pati–Salam generator keeps its left-handed and
  right-handed components. Its color component acts alike on the four colors of each of the three
  generations. -/
noncomputable def ColorFlavorGaugeAlgebra.inclPatiSalam :
    GaugeAlgebra →ₗ⁅ℝ⁆ ColorFlavorGaugeAlgebra :=
  ((((defining 4).tensorProduct (defining 3)).toLieHom.comp (LieHom.inl ℝ _ _)).comp
    (LieHom.fst ℝ _ _)).prod (LieHom.snd ℝ _ _)

/-- A Pati–Salam generator has the same left-handed and right-handed components in
  `su(12) ⊕ su(2) ⊕ su(2)`. -/
@[simp]
lemma ColorFlavorGaugeAlgebra.inclPatiSalam_snd (a : GaugeAlgebra) :
    (ColorFlavorGaugeAlgebra.inclPatiSalam a).2 = a.2 := rfl

/-- The `su(12)` component of a Pati–Salam generator does not change the generation. Between the
  color `c` of generation `f` and the color `c'` of generation `g`, its entry is that of the
  `su(4)` component between `c` and `c'` when `f = g`, and zero otherwise. -/
lemma ColorFlavorGaugeAlgebra.inclPatiSalam_fst_apply (a : GaugeAlgebra) (c c' : Fin 4)
    (f g : Fin 3) :
    (ColorFlavorGaugeAlgebra.inclPatiSalam a).1.1 (finProdFinEquiv (c, f))
      (finProdFinEquiv (c', g)) = if f = g then a.1.1 c c' else 0 := by
  have h := representationMatrix_tensorProduct_apply (defining 4) (defining 3)
    (a.1, 0) c c' f g
  simp only [defining_representationMatrix, representationMatrix_zero, Matrix.zero_apply,
    mul_zero, add_zero, Matrix.one_apply, mul_ite, mul_one] at h
  exact h

/-!

## B. The embedding is injective and not onto

-/

/-- Different Pati–Salam generators are different generators of `su(12) ⊕ su(2) ⊕ su(2)`, so the
  Pati–Salam gauge algebra is a subalgebra of it. -/
lemma ColorFlavorGaugeAlgebra.injective_inclPatiSalam :
    Function.Injective ColorFlavorGaugeAlgebra.inclPatiSalam := by
  rintro ⟨X, a⟩ ⟨X', a'⟩ h
  have h1 := injective_toLieHom_tensorProduct_defining (n := 4) (m := 3) (by norm_num)
    (by norm_num) (a₁ := (X, 0)) (a₂ := (X', 0)) (congrArg Prod.fst h)
  rw [(Prod.mk.inj h1).1, show a = a' from congrArg Prod.snd h]

/-- The Pati–Salam gauge algebra is not all of `su(12) ⊕ su(2) ⊕ su(2)`. A flavor generator, which
  acts differently on different generations, is not a Pati–Salam generator. -/
lemma ColorFlavorGaugeAlgebra.not_surjective_inclPatiSalam :
    ¬ Function.Surjective ColorFlavorGaugeAlgebra.inclPatiSalam := by
  intro h
  set Y : SULieAlgebra 3 ℂ := SULieAlgebra.diagonal ![1, -1, 0] (by simp [Fin.sum_univ_three])
  obtain ⟨a, ha⟩ := h (((defining 4).tensorProduct (defining 3)).toLieHom (0, Y), 0)
  have h1 := injective_toLieHom_tensorProduct_defining (n := 4) (m := 3) (by norm_num)
    (by norm_num) (a₁ := (a.1, 0)) (a₂ := (0, Y)) (congrArg Prod.fst ha)
  have h2 := congrArg (fun y : SULieAlgebra 3 ℂ => y.1 0 0) (Prod.ext_iff.mp h1).2
  simp [Y] at h2

end PatiSalam
