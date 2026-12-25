/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamThreeGenerations
/-!

# The three Pati–Salam gauge algebras are not minimal

## i. Overview

The algebra `su(4)^⊕3 ⊕ su(2)^⊕6` of `SemisimpleExtension.threePatiSalam` gives each of the three
generations its own Pati–Salam gauge algebra. It contains a smaller semisimple extension of the
Standard Model gauge algebra, the usual Pati–Salam model, where a single gauge algebra
`su(4) ⊕ su(2) ⊕ su(2)` acts alike on every generation. So it is not a minimal extension.

This agrees with Allanach, Gripaios and Tooby-Smith. The algebra is row 340 of their Table II,
which lists the algebras for three generations that are neither maximal nor minimal.

## ii. Key results

- `SemisimpleExtension.not_isMinimal_threePatiSalam` : the extension `su(4)^⊕3 ⊕ su(2)^⊕6` is
  not minimal.

## iii. Table of contents

- A. The extension is not minimal

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 13,
  Table II, row 340, the algebra `su(4)^⊕3 ⊕ su(2)^⊕6`, neither maximal nor minimal,
  https://arxiv.org/pdf/2104.14555v3#page=13 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace SemisimpleExtension

/-!

## A. The extension is not minimal

-/

/-- The extension `su(4)^⊕3 ⊕ su(2)^⊕6` of three generations is not minimal. It contains the
  smaller Pati–Salam extension for three generations. -/
lemma not_isMinimal_threePatiSalam : ¬ threePatiSalam.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToThreePatiSalam
    Hom.not_isEquivalence_patiSalamThreeGenerationsToThreePatiSalam

end SemisimpleExtension
