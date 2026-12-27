/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.GeorgiGlashow
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalam
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.ShareFirstTwoGenerations
/-!

# Two Georgi–Glashow gauge algebras and one Pati–Salam gauge algebra

## i. Overview

With three generations of fermions, each with a right-handed neutrino, different generations can
be unified in different ways. Here each of the first two generations has its own Georgi–Glashow
gauge algebra `su(5)`, and the third has the Pati–Salam gauge algebra
`ps = su(4) ⊕ su(2) ⊕ su(2)`. This is row 242 of Table II of Allanach, Gripaios and
Tooby-Smith.

## ii. Key results

- `SemisimpleExtension.twoGeorgiGlashowPatiSalam` : the extension `su(5)^⊕2 ⊕ ps` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_twoGeorgiGlashowPatiSalam` : it is anomaly free.
- `SemisimpleExtension.not_isMinimal_twoGeorgiGlashowPatiSalam` : it is not minimal.

## iii. Table of contents

- A. The extension `su(5)^⊕2 ⊕ ps`
- B. Not minimal

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 10,
  Table II, row 242, the algebra `su(5)^⊕2 ⊕ ps` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=10 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(5)^⊕2 ⊕ ps`

-/

/-- The algebra `su(5)^⊕2 ⊕ ps` as a semisimple extension of the Standard Model gauge algebra,
  for three generations of fermions with right-handed neutrinos. Each of the two `su(5)` acts on one
  of the first two generations, and the Pati–Salam gauge algebra `ps` acts on the third. -/
noncomputable def twoGeorgiGlashowPatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      ((GeorgiGlashow.GaugeAlgebra × GeorgiGlashow.GaugeAlgebra) ×
        PatiSalam.GaugeAlgebra) :=
  (georgiGlashow.addGeneration georgiGlashow).addGeneration patiSalam

/-- A Standard Model generator is sent to its image in each of the two Georgi–Glashow gauge
  algebras and in the Pati–Salam gauge algebra. -/
@[simp]
lemma twoGeorgiGlashowPatiSalam_embedding : twoGeorgiGlashowPatiSalam.embedding =
    (georgiGlashow.embedding.prod georgiGlashow.embedding).prod
      patiSalam.embedding := rfl

/-- Each of the three gauge algebras acts on its own generation only. -/
@[simp]
lemma twoGeorgiGlashowPatiSalam_fermionRepresentation :
    twoGeorgiGlashowPatiSalam.fermionRepresentation =
    (georgiGlashow.fermionRepresentation.prod georgiGlashow.fermionRepresentation).prod
      patiSalam.fermionRepresentation := rfl

/-- The extension `su(5)^⊕2 ⊕ ps` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_twoGeorgiGlashowPatiSalam :
    twoGeorgiGlashowPatiSalam.fermionRepresentation.IsAnomalyFree := by
  rw [twoGeorgiGlashowPatiSalam_fermionRepresentation,
    FermionRepresentation.isAnomalyFree_prod_iff, FermionRepresentation.isAnomalyFree_prod_iff]
  exact ⟨⟨isAnomalyFree_georgiGlashow, isAnomalyFree_georgiGlashow⟩,
    isAnomalyFree_patiSalam⟩

/-!

## B. Not minimal

-/

/-- The extension `su(5)^⊕2 ⊕ ps` of three generations is not minimal. It contains the smaller
  extension `su(5) ⊕ ps`, in which the first two generations share one gauge algebra. -/
lemma not_isMinimal_twoGeorgiGlashowPatiSalam : ¬ twoGeorgiGlashowPatiSalam.IsMinimal :=
  not_isMinimal_addGeneration_addGeneration georgiGlashow patiSalam

end SemisimpleExtension
