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

# Two Pati–Salam gauge algebras and one Georgi–Glashow gauge algebra

## i. Overview

With three generations of fermions, each with a right-handed neutrino, different generations can
be unified in different ways. Here each of the first two generations has its own Pati–Salam gauge
algebra `ps = su(4) ⊕ su(2) ⊕ su(2)`, and the third has the Georgi–Glashow gauge algebra
`su(5)`. This is row 332 of Table II of Allanach, Gripaios and Tooby-Smith.

## ii. Key results

- `SemisimpleExtension.twoPatiSalamGeorgiGlashow` : the extension `ps^⊕2 ⊕ su(5)` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_twoPatiSalamGeorgiGlashow` : it is anomaly free.
- `SemisimpleExtension.not_isMinimal_twoPatiSalamGeorgiGlashow` : it is not minimal.

## iii. Table of contents

- A. The extension `ps^⊕2 ⊕ su(5)`
- B. Not minimal

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 13,
  Table II, row 332, the algebra `ps^⊕2 ⊕ su(5)` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=13 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `ps^⊕2 ⊕ su(5)`

-/

/-- The algebra `ps^⊕2 ⊕ su(5)` as a semisimple extension of the Standard Model gauge algebra,
  for three generations of fermions with right-handed neutrinos. Each of the two Pati–Salam gauge
  algebras `ps` acts on one of the first two generations, and `su(5)` acts on the third. -/
noncomputable def twoPatiSalamGeorgiGlashow :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      ((PatiSalam.GaugeAlgebra × PatiSalam.GaugeAlgebra) ×
        GeorgiGlashow.GaugeAlgebra) :=
  (patiSalam.addGeneration patiSalam).addGeneration georgiGlashow

/-- A Standard Model generator is sent to its image in each of the two Pati–Salam gauge algebras
  and in the Georgi–Glashow gauge algebra. -/
@[simp]
lemma twoPatiSalamGeorgiGlashow_embedding : twoPatiSalamGeorgiGlashow.embedding =
    (patiSalam.embedding.prod patiSalam.embedding).prod georgiGlashow.embedding := rfl

/-- Each of the three gauge algebras acts on its own generation only. -/
@[simp]
lemma twoPatiSalamGeorgiGlashow_fermionRepresentation :
    twoPatiSalamGeorgiGlashow.fermionRepresentation =
    (patiSalam.fermionRepresentation.prod patiSalam.fermionRepresentation).prod
      georgiGlashow.fermionRepresentation := rfl

/-- The extension `ps^⊕2 ⊕ su(5)` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_twoPatiSalamGeorgiGlashow :
    twoPatiSalamGeorgiGlashow.fermionRepresentation.IsAnomalyFree := by
  rw [twoPatiSalamGeorgiGlashow_fermionRepresentation,
    FermionRepresentation.isAnomalyFree_prod_iff, FermionRepresentation.isAnomalyFree_prod_iff]
  exact ⟨⟨isAnomalyFree_patiSalam, isAnomalyFree_patiSalam⟩, isAnomalyFree_georgiGlashow⟩

/-!

## B. Not minimal

-/

/-- The extension `ps^⊕2 ⊕ su(5)` of three generations is not minimal. It contains the smaller
  extension `ps ⊕ su(5)`, in which the first two generations share one gauge algebra. -/
lemma not_isMinimal_twoPatiSalamGeorgiGlashow : ¬ twoPatiSalamGeorgiGlashow.IsMinimal :=
  not_isMinimal_addGeneration_addGeneration patiSalam georgiGlashow

end SemisimpleExtension
