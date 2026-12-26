/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
/-!

# The gauge algebra of the Georgi–Glashow model

## i. Overview

The Georgi–Glashow model (Georgi and Glashow, 1974) unifies the strong, weak and hypercharge
interactions in the single gauge group `SU(5)`. Its gauge algebra is `su(5)`. We use the hermitian
presentation of `SULieAlgebra`, where a generator `T` gives the group elements `exp(i θ T)`.

The gauge algebra is semisimple. This is unlike the Standard Model gauge algebra, with its abelian
hypercharge factor `u(1)`.

The first three of the five indices are the colors, and the last two are the weak indices.

## ii. Key results

- `GeorgiGlashow.GaugeAlgebra` : the gauge algebra `su(5)`.
- `GeorgiGlashow.GaugeAlgebra.isSemisimple` : the gauge algebra is semisimple.
- `GeorgiGlashow.GaugeAlgebra.ext_castAdd_natAdd` : two generators are equal when they agree on the
  color indices, on the weak indices, and between the two.

## iii. Table of contents

- A. The gauge algebra

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the gauge group `SU(5)`),
  https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `su(5)` is one of the unification algebras for one generation of fermions,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace GeorgiGlashow

/-!

## A. The gauge algebra

-/

/-- The gauge algebra `su(5)` of the Georgi–Glashow model, the Lie algebra of the gauge group
  `SU(5)`. Its elements are the traceless hermitian `5 × 5` matrices. The model is due to Georgi
  and Glashow (1974). -/
abbrev GaugeAlgebra : Type := SULieAlgebra 5 ℂ

/-- The Georgi–Glashow gauge algebra `su(5)` is semisimple. -/
lemma GaugeAlgebra.isSemisimple : LieAlgebra.IsSemisimple ℝ GaugeAlgebra := inferInstance

/-- Two generators of `su(5)` are equal when they agree between color indices, between weak
  indices, and from weak to color indices. The remaining entries agree since both are hermitian. -/
lemma GaugeAlgebra.ext_castAdd_natAdd {X Y : GaugeAlgebra}
    (hcolor : ∀ c d : Fin 3, X.1 (Fin.castAdd 2 c) (Fin.castAdd 2 d) =
      Y.1 (Fin.castAdd 2 c) (Fin.castAdd 2 d))
    (hweak : ∀ k l : Fin 2, X.1 (Fin.natAdd 3 k) (Fin.natAdd 3 l) =
      Y.1 (Fin.natAdd 3 k) (Fin.natAdd 3 l))
    (hmixed : ∀ (c : Fin 3) (k : Fin 2), X.1 (Fin.castAdd 2 c) (Fin.natAdd 3 k) =
      Y.1 (Fin.castAdd 2 c) (Fin.natAdd 3 k)) : X = Y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  refine Fin.addCases (m := 3) (n := 2) (fun c => ?_) (fun k => ?_) i <;>
  refine Fin.addCases (m := 3) (n := 2) (fun d => ?_) (fun l => ?_) j
  · exact hcolor c d
  · exact hmixed c l
  · rw [← X.star_val_eq, ← Y.star_val_eq, Matrix.star_apply, Matrix.star_apply, hmixed]
  · exact hweak k l

end GeorgiGlashow
