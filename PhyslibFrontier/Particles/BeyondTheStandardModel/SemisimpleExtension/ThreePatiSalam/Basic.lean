/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.AddGeneration
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalam
/-!

# Three Pati–Salam gauge algebras, one for each generation

## i. Overview

With three generations of fermions, each with a right-handed neutrino, every generation can have
its own Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)`. Each acts on its generation in the
`(4, 2, 1) ⊕ (4̄, 1, 2)` and leaves the other two generations alone. Together they form the
algebra `su(4)^⊕3 ⊕ su(2)^⊕6`, acting on the `48` fermions.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 340, the last row, of Table II of Allanach, Gripaios and Tooby-Smith, one of
the 340 algebras they find for three generations.

## ii. Key results

- `SemisimpleExtension.threePatiSalam` : the extension `su(4)^⊕3 ⊕ su(2)^⊕6` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_threePatiSalam` : it is anomaly free.

## iii. Table of contents

- A. The extension `su(4)^⊕3 ⊕ su(2)^⊕6`

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 13,
  Table II, row 340, the algebra `su(4)^⊕3 ⊕ su(2)^⊕6` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=13 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4)^⊕3 ⊕ su(2)^⊕6`

-/

/-- The algebra `su(4)^⊕3 ⊕ su(2)^⊕6` as a semisimple extension of the Standard Model gauge
  algebra, for three generations of fermions with right-handed neutrinos. It is made of three
  Pati–Salam gauge algebras `su(4) ⊕ su(2) ⊕ su(2)`, each acting on one generation only. -/
noncomputable def threePatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      ((PatiSalam.GaugeAlgebra × PatiSalam.GaugeAlgebra) × PatiSalam.GaugeAlgebra) :=
  (patiSalam.addGeneration patiSalam).addGeneration patiSalam

/-- A Standard Model generator is sent to its image in each of the three Pati–Salam gauge
  algebras. -/
@[simp]
lemma threePatiSalam_embedding : threePatiSalam.embedding =
    (patiSalam.embedding.prod patiSalam.embedding).prod patiSalam.embedding := rfl

/-- Each of the three Pati–Salam gauge algebras acts on its own generation as in `patiSalam`. -/
@[simp]
lemma threePatiSalam_fermionRepresentation : threePatiSalam.fermionRepresentation =
    (patiSalam.fermionRepresentation.prod patiSalam.fermionRepresentation).prod
      patiSalam.fermionRepresentation := rfl

/-- The extension `su(4)^⊕3 ⊕ su(2)^⊕6` of three generations is anomaly free, so it can be
  gauged. -/
lemma isAnomalyFree_threePatiSalam : threePatiSalam.fermionRepresentation.IsAnomalyFree := by
  rw [threePatiSalam_fermionRepresentation, FermionRepresentation.isAnomalyFree_prod_iff,
    FermionRepresentation.isAnomalyFree_prod_iff]
  exact ⟨⟨isAnomalyFree_patiSalam, isAnomalyFree_patiSalam⟩, isAnomalyFree_patiSalam⟩

end SemisimpleExtension
