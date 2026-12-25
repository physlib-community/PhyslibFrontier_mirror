/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamFlavorSymmetry
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.TwoPatiSalam
/-!

# The Pati–Salam flavor symmetry of two generations, with a third generation

## i. Overview

With three generations of fermions, each with a right-handed neutrino, the first two generations
can have the algebra `su(4) ⊕ su(2)^⊕4`, the Pati–Salam gauge algebra with a flavor symmetry. The
third generation then has a Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` of its own. The first
algebra acts on the first two generations in the `(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`, and leaves
the third generation alone. The second algebra acts on the third generation only, in the
`(4, 2, 1) ⊕ (4̄, 1, 2)`. Together they form the algebra `su(4)^⊕2 ⊕ su(2)^⊕6`, acting on the `48`
fermions.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 334 of Table II of Allanach, Gripaios and Tooby-Smith, which lists the
algebras for three generations that are neither maximal nor minimal.

That it is not minimal is proved here. Its generators with no flavor component form the algebra
`su(4)^⊕2 ⊕ su(2)^⊕4` of `SemisimpleExtension.twoPatiSalam`, where the first two generations
share one Pati–Salam gauge algebra. That it is not maximal is not proved here.

## ii. Key results

- `SemisimpleExtension.patiSalamFlavorSymmetryAddGeneration` : the extension
  `su(4)^⊕2 ⊕ su(2)^⊕6` of three generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamFlavorSymmetryAddGeneration` : it is anomaly free.
- `SemisimpleExtension.Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration` : it contains the
  extension `su(4)^⊕2 ⊕ su(2)^⊕4` of two Pati–Salam gauge algebras.
- `SemisimpleExtension.not_isMinimal_patiSalamFlavorSymmetryAddGeneration` : it is not minimal.

## iii. Table of contents

- A. The extension `su(4)^⊕2 ⊕ su(2)^⊕6`
- B. The two Pati–Salam gauge algebras inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 13,
  Table II, row 334, the algebra `su(4)^⊕2 ⊕ su(2)^⊕6` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=13
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4)^⊕2 ⊕ su(2)^⊕6`

-/

/-- The algebra `su(4)^⊕2 ⊕ su(2)^⊕6` as a semisimple extension of the Standard Model gauge
  algebra, for three generations of fermions with right-handed neutrinos. The algebra
  `su(4) ⊕ su(2)^⊕4`, the Pati–Salam gauge algebra with a flavor symmetry, acts on the first two
  generations only. A Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` acts on the third
  generation only. -/
noncomputable def patiSalamFlavorSymmetryAddGeneration :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (PatiSalam.FlavorSymmetryGaugeAlgebra × PatiSalam.GaugeAlgebra) :=
  patiSalamFlavorSymmetry.addGeneration patiSalam

/-- A Standard Model generator is sent to its image in the algebra `su(4) ⊕ su(2)^⊕4` of the
  first two generations, together with its image in the Pati–Salam gauge algebra of the third. -/
@[simp]
lemma patiSalamFlavorSymmetryAddGeneration_embedding :
    patiSalamFlavorSymmetryAddGeneration.embedding =
      patiSalamFlavorSymmetry.embedding.prod patiSalam.embedding := rfl

/-- The algebra `su(4) ⊕ su(2)^⊕4` acts on the first two generations as in
  `patiSalamFlavorSymmetry`, and the Pati–Salam gauge algebra acts on the third generation as in
  `patiSalam`. -/
@[simp]
lemma patiSalamFlavorSymmetryAddGeneration_fermionRepresentation :
    patiSalamFlavorSymmetryAddGeneration.fermionRepresentation =
      patiSalamFlavorSymmetry.fermionRepresentation.prod patiSalam.fermionRepresentation := rfl

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕6` of three generations is anomaly free, so it can be
  gauged. -/
lemma isAnomalyFree_patiSalamFlavorSymmetryAddGeneration :
    patiSalamFlavorSymmetryAddGeneration.fermionRepresentation.IsAnomalyFree :=
  (isAnomalyFree_addGeneration_iff _ _).mpr
    ⟨isAnomalyFree_patiSalamFlavorSymmetry, isAnomalyFree_patiSalam⟩

/-!

## B. The two Pati–Salam gauge algebras inside it

The Pati–Salam gauge algebra is inside `su(4) ⊕ su(2)^⊕4`, as the generators with no flavor
component. Such a generator does not mix the first two generations, and acts alike on each.

-/

/-- The generators of `su(4)^⊕2 ⊕ su(2)^⊕6` with no flavor component act on the three
  generations as the two Pati–Salam gauge algebras of `twoPatiSalam` do. -/
lemma patiSalamFlavorSymmetryAddGeneration_fermionRepresentation_comp_prodMap :
    patiSalamFlavorSymmetryAddGeneration.fermionRepresentation.comp
        (PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam.prodMap LieHom.id) =
      twoPatiSalam.fermionRepresentation :=
  congrArg (fun R => R.prod patiSalam.fermionRepresentation)
    PatiSalam.reindex_twoGenerationsWithFlavorSymmetry_comp_inclPatiSalam

/-- The morphism from the extension `su(4)^⊕2 ⊕ su(2)^⊕4` of two Pati–Salam gauge algebras to the
  extension `su(4)^⊕2 ⊕ su(2)^⊕6`. It sends a generator of the first Pati–Salam gauge algebra to
  the same generator of `su(4) ⊕ su(2)^⊕4`, with no flavor component. It keeps a generator of the
  second Pati–Salam gauge algebra, and needs no change of fermion basis. -/
noncomputable def Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration :
    Hom twoPatiSalam patiSalamFlavorSymmetryAddGeneration where
  toLieHom := PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam.prodMap LieHom.id
  injective := fun _ _ h => Prod.ext
    (PatiSalam.FlavorSymmetryGaugeAlgebra.injective_inclPatiSalam (congrArg Prod.fst h))
    (congrArg Prod.snd h :)
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    exact congrArg (fun R : FermionRepresentation _ _ => R.toLieHom x)
      patiSalamFlavorSymmetryAddGeneration_fermionRepresentation_comp_prodMap

/-- A generator of the first Pati–Salam gauge algebra is sent to the same generator of
  `su(4) ⊕ su(2)^⊕4`, with no flavor component, and a generator of the second is kept. -/
@[simp]
lemma Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration_toLieHom :
    Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration.toLieHom =
      PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam.prodMap LieHom.id := rfl

/-- The morphism from the extension `su(4)^⊕2 ⊕ su(2)^⊕4` to the extension
  `su(4)^⊕2 ⊕ su(2)^⊕6` needs no change of fermion basis. -/
@[simp]
lemma Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration_unitary :
    Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration.unitary = 1 := rfl

/-- The algebra `su(4)^⊕2 ⊕ su(2)^⊕6` has flavor generators, which mix the first two
  generations. So it is strictly larger than the two Pati–Salam gauge algebras of
  `su(4)^⊕2 ⊕ su(2)^⊕4`. -/
lemma Hom.not_isEquivalence_twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration :
    ¬ Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration.IsEquivalence := fun h =>
  PatiSalam.FlavorSymmetryGaugeAlgebra.not_surjective_inclPatiSalam fun y => by
    obtain ⟨x, hx⟩ := h (y, 0)
    exact ⟨x.1, congrArg Prod.fst hx⟩

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕6` of three generations is not minimal. It contains the
  smaller extension `su(4)^⊕2 ⊕ su(2)^⊕4` of two Pati–Salam gauge algebras. -/
lemma not_isMinimal_patiSalamFlavorSymmetryAddGeneration :
    ¬ patiSalamFlavorSymmetryAddGeneration.IsMinimal :=
  not_isMinimal_of_hom Hom.twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration
    Hom.not_isEquivalence_twoPatiSalamToPatiSalamFlavorSymmetryAddGeneration

end SemisimpleExtension
