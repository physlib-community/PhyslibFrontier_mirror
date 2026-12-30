/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.PhotonHelicityEquiv
/-!

# Embedding a photon of fixed helicity

## i. Overview

For a photon moving along the z axis, each helicity gives an invariant line in the complex
polarization space. We bundle the embedding of each line as an intertwining map for the
lifted little group. This lets us work with one helicity without carrying a second amplitude.
The two embeddings together recover `Lorentz.Vector.photonHelicityEquiv`.

## ii. Key results

- `Lorentz.Vector.photonHelicityMap` : the embedding for either sign of the helicity.
- `Lorentz.Vector.photonHelicityMap_injective` : the polarization determines the amplitude.
- `Lorentz.Vector.photonHelicityEquiv_eq_add_photonHelicityMap` : decomposition into helicities.

## iii. Table of contents

- A. Embedding a single helicity
- B. Decomposition into helicities

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace TensorProduct Complex

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Embedding a single helicity

-/

/-- The embedding of the photon helicity representation of sign `s` into the complex
polarizations by multiplication with the circular polarization of helicity `s`. -/
noncomputable def photonHelicityMap (c : SpeedOfLight) (hE : E ≠ 0) (s : ℤˣ) :
    Representation.IntertwiningMap (helicityRepresentation c hE (-2 * (s : ℤ)))
      (complexLittleGroupRep (masslessMomentum c E (2 : Fin 3))) where
  toLinearMap := LinearMap.toSpanSingleton ℂ _ (circularPolarization c E s)
  isIntertwining' A := LinearMap.ext fun a =>
    (complexLittleGroupRep_smul_circularPolarization hE s A a).symm

variable (hE : E ≠ 0)

lemma photonHelicityMap_apply (s : ℤˣ) (a : ℂ) :
    photonHelicityMap c hE s a = a • circularPolarization c E s := rfl

/-- The complex polarization of a photon of given helicity determines its amplitude. -/
lemma photonHelicityMap_injective (s : ℤˣ) : Function.Injective (photonHelicityMap c hE s) := by
  have hs : circularPolarization c E s ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using (circularBasis c hE).ne_zero 0
    · simpa using (circularBasis c hE).ne_zero 1
  intro a b hab
  exact smul_left_injective ℂ hs hab

/-!

## B. Decomposition into helicities

-/

/-- The photon polarization is the sum of its positive and negative helicity parts. -/
lemma photonHelicityEquiv_eq_add_photonHelicityMap (v : ℂ × ℂ) :
    photonHelicityEquiv c hE v = photonHelicityMap c hE 1 v.1 + photonHelicityMap c hE (-1) v.2 :=
  photonHelicityEquiv_apply hE v

/-- The decomposition of a photon polarization into helicity amplitudes is unique. -/
lemma existsUnique_add_photonHelicityMap_eq
    (u : ℂ ⊗[ℝ] PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    ∃! v : ℂ × ℂ, photonHelicityMap c hE 1 v.1 + photonHelicityMap c hE (-1) v.2 = u := by
  simp_rw [← photonHelicityEquiv_eq_add_photonHelicityMap]
  exact (EquivLike.bijective (photonHelicityEquiv c hE)).existsUnique u

end Vector

end Lorentz
