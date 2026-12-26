/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.BlockDiagonal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.XYBosonGenerator
/-!

# The Standard Model gauge algebra is a maximal subalgebra of `su(5)`

## i. Overview

No gauge algebra lies strictly between the Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` and
the Georgi–Glashow gauge algebra `su(5)`. That is, the first is a maximal subalgebra of the second.

The reason is that the X and Y bosons form a single multiplet of the Standard Model, the
`(3, 2)_{-5/6}` with its antiparticles. A larger subalgebra has a generator outside the Standard
Model, so it contains an X and Y boson generator. Gluons, weak bosons and the hypercharge boson
turn this one into all the others, so the subalgebra is all of `su(5)`. The same argument works for
the block diagonal generators of any `su(m + n)`, and is `SULieAlgebra.isCoatom_blockDiagonal`.

## ii. Key results

- `GeorgiGlashow.GaugeAlgebra.range_inclStandardModel` : the Standard Model generators are the
  block diagonal generators of `su(5)`.
- `GeorgiGlashow.GaugeAlgebra.isCoatom_range_inclStandardModel` : the Standard Model gauge algebra
  is a maximal subalgebra of `su(5)`.

## iii. Table of contents

- A. The Standard Model gauge algebra is a maximal subalgebra

## iv. References

* Wikipedia contributors, X and Y bosons, section Origin (the adjoint `24` of `SU(5)` is that of
  the Standard Model with the X and Y bosons in the `(3, 2)_{-5/6} ⊕ (3̄, 2)_{5/6}`).
  <https://en.wikipedia.org/wiki/X_and_Y_bosons#Origin>. [ref: wikipedia_x_and_y_bosons]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4, Table I,
  row 25, where `su(5)` is a minimal extension of the Standard Model gauge algebra,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace GeorgiGlashow

namespace GaugeAlgebra

/-!

## A. The Standard Model gauge algebra is a maximal subalgebra

-/

/-- The Standard Model gauge algebra is the subalgebra of the generators of `su(5)` that do not mix
  the three color indices with the two weak indices. -/
lemma range_inclStandardModel : inclStandardModel.range = SULieAlgebra.blockDiagonal 3 2 := by
  refine le_antisymm ?_ fun X hX => ?_
  · rintro _ ⟨a, rfl⟩
    exact val_inclStandardModel_castAdd_natAdd a
  · obtain ⟨a, B, rfl⟩ := exists_eq_inclStandardModel_add_xyBosonGenerator X
    have hB : B = 0 := Matrix.ext fun c k => by
      simpa [val_inclStandardModel_castAdd_natAdd] using hX c k
    exact ⟨a, by simp [hB]⟩

/-- The Standard Model gauge algebra is a maximal subalgebra of the Georgi–Glashow gauge algebra
  `su(5)`. It is not all of `su(5)`, and the only larger subalgebra is `su(5)` itself. -/
lemma isCoatom_range_inclStandardModel : IsCoatom inclStandardModel.range :=
  range_inclStandardModel ▸ SULieAlgebra.isCoatom_blockDiagonal 3 2

end GaugeAlgebra

end GeorgiGlashow
