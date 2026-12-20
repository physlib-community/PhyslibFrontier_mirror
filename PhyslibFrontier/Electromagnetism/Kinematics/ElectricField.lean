/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.ElectricField
/-!

# The electric field of a sum of potentials

## i. Overview

The electric field depends linearly on the electromagnetic potential. In this module we show
that the electric field of the sum of two potentials is the sum of their electric fields. This
is the superposition principle for the electric field. It is used, for example, to add the
field of a source and the field of its image in a mirror.

## ii. Key results

- `ElectromagneticPotential.electricField_add` : the electric field of a sum of potentials.

## iii. Table of contents

- A. The electric field of a sum of potentials

## iv. References

* None.

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The electric field of a sum of potentials

-/

/-- The electric field of the sum of two potentials is the sum of their electric fields. -/
lemma electricField_add {c : SpeedOfLight} {A B : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) :
    (A + B).electricField c = A.electricField c + B.electricField c := by
  funext t x
  ext i
  have hAB : Differentiable ℝ (A + B) := hA.add hB
  rw [electricField_eq_toFieldStrength_eval _ _ _ _ hAB,
    toFieldStrength_eval_add _ _ _ hA hB, Pi.add_apply, Pi.add_apply, PiLp.add_apply,
    electricField_eq_toFieldStrength_eval _ _ _ _ hA,
    electricField_eq_toFieldStrength_eval _ _ _ _ hB, mul_add]

end ElectromagneticPotential

end Electromagnetism
