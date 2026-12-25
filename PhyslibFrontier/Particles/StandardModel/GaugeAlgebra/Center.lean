/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basis
public import Mathlib.Algebra.Lie.Semisimple.Basic
/-!

# The center of the Standard Model gauge algebra

## i. Overview

The center of a Lie algebra is the set of its elements whose bracket with every element vanishes.
The gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` of the Standard Model has a non-zero center: the
hypercharge generator, the basis element `1` of the `u(1)` factor, commutes with every gluon and
weak-isospin generator.

A semisimple Lie algebra, a direct sum of simple ones, has zero center. So the Standard Model gauge
algebra is not semisimple. This is why unification models look for a semisimple algebra that
contains it, such as `su(5)`, `so(10)` or the Pati–Salam algebra `su(4) ⊕ su(2) ⊕ su(2)`, and in
which hypercharge becomes one generator among many. Allanach, Gripaios and Tooby-Smith classify all
such semisimple extensions that act on three generations of Standard Model fermions plus three
right-handed neutrinos.

## ii. Key results

- `stdBasis_inr_inr_mem_center` : the hypercharge generator, the `u(1)` basis element, lies in the
  center.
- `center_ne_bot` : the center of the gauge algebra is not zero.
- `not_isSemisimple` : the gauge algebra is not semisimple.

## iii. Table of contents

- A. The hypercharge generator is central
- B. The gauge algebra is not semisimple

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(3) ⊕ su(2) ⊕ u(1)` is noted not to be semisimple,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* Wikipedia contributors, Semisimple Lie algebra, section Basic properties (the center of a
  semisimple Lie algebra is zero, since the center is an abelian ideal).
  <https://en.wikipedia.org/wiki/Semisimple_Lie_algebra#Basic_properties>.
  [ref: wikipedia_semisimple_lie_algebra]

-/

@[expose] public section

namespace StandardModel

namespace GaugeAlgebra

/-!

## A. The hypercharge generator is central

-/

/-- The hypercharge generator, the basis element `1` of the `u(1)` factor, commutes with every
  element of the gauge algebra: it has no `su(3)` or `su(2)` part, and the `u(1)` factor is
  abelian. -/
lemma stdBasis_inr_inr_mem_center (i : Fin 1) :
    stdBasis (Sum.inr (Sum.inr i)) ∈ LieAlgebra.center ℝ GaugeAlgebra := by
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  intro a
  simp [LieAlgebra.Prod.bracket_apply, trivial_lie_zero]

/-- The center of the gauge algebra is not zero, since it contains the hypercharge
  generator. -/
lemma center_ne_bot : LieAlgebra.center ℝ GaugeAlgebra ≠ ⊥ := by
  intro h
  have hmem := stdBasis_inr_inr_mem_center 0
  rw [h, LieSubmodule.mem_bot] at hmem
  exact stdBasis.ne_zero _ hmem

/-!

## B. The gauge algebra is not semisimple

-/

/-- The gauge algebra has a non-zero radical, its largest solvable ideal: the central hypercharge
  direction spans an abelian, and so solvable, ideal. -/
lemma not_hasTrivialRadical : ¬ LieAlgebra.HasTrivialRadical ℝ GaugeAlgebra := by
  intro _
  exact center_ne_bot (LieAlgebra.center_eq_bot ℝ GaugeAlgebra)

/-- The Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` is not semisimple, because of its
  `u(1)` hypercharge factor. -/
lemma not_isSemisimple : ¬ LieAlgebra.IsSemisimple ℝ GaugeAlgebra := by
  intro _
  exact not_hasTrivialRadical inferInstance

end GaugeAlgebra

end StandardModel
