/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.LittleGroupRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.MinkowskiForm
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Transport
/-!

# The linear polarizations of a photon

## i. Overview

A photon of energy `E` moving along the z axis has the four-momentum `masslessMomentum c E 2`,
where `c` is the speed of light. Its polarizations are the four-vectors `ε` satisfying the Lorenz
condition `⟪masslessMomentum c E 2, ε⟫ₘ = 0`. Two such vectors give the same polarization when
they differ by a multiple of the four-momentum, a gauge transformation. The polarizations form the
space `Lorentz.Vector.PolarizationSpace (masslessMomentum c E 2)`.

In this module we define the two linear polarizations `Lorentz.Vector.linearPolarization c E i`.
They are the classes of the unit vectors along the x axis (`i = 0`) and the y axis (`i = 1`),
transverse to the motion. For nonzero energy they form a basis of the polarization space, so a
photon has exactly two independent polarization states.

We then compute how the little group of the photon acts on them, through
`Lorentz.Vector.PolarizationSpace.littleGroupRep`. Every element of its lift to `SL(2, ℂ)` is a
null rotation times an axial rotation.
- A null rotation (`Lorentz.Vector.nullRotation`) changes a polarization only by a gauge
  transformation. So it acts trivially on the polarization space
  (`Lorentz.Vector.littleGroupRep_nullRotation`). The photon is therefore not a continuous-spin
  particle. The action depends only on the helicity phase
  (`Lorentz.Vector.littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase`).
- The axial rotation of the phase `w` (`Lorentz.Vector.axialRotation`) rotates the two linear
  polarizations into each other by the angle of `w ^ 2`. The phase `w = exp(i θ / 2)` lifts the
  rotation by `θ` about the direction of motion. For this phase the polarizations are rotated by
  the angle `θ`.

Over the complex numbers, the circular polarizations `e_x ± i e_y` therefore pick up the phases
`exp(∓ i θ)`. These are the helicities `± 1` of the photon. The circular polarizations are
`Lorentz.Vector.circularPolarization`, defined on the complex polarizations.

The two linear polarizations are orthonormal for minus the Minkowski product of polarizations,
`Lorentz.Vector.PolarizationSpace.minkowskiForm`. A Lorentz transformation preserves this product.
So the linear polarizations carried to any other momentum are orthonormal too.

## ii. Key results

- `Lorentz.Vector.linearPolarization` : the linear polarizations of a photon moving along the
  z axis, along the x and y axes.
- `Lorentz.Vector.linearIndependent_linearPolarization` : they are linearly independent.
- `Lorentz.Vector.span_range_linearPolarization` : for nonzero energy, they span the polarization
  space.
- `Lorentz.Vector.littleGroupRep_axialRotation_linearPolarization_zero` and
  `Lorentz.Vector.littleGroupRep_axialRotation_linearPolarization_one` : an axial rotation rotates
  the linear polarizations into each other.
- `Lorentz.Vector.transport_linearPolarization_zero` and
  `Lorentz.Vector.transport_linearPolarization_one` : two `SL(2, ℂ)` matrices that take the
  momentum of a photon moving along the z axis to the same momentum carry its linear
  polarizations to polarizations related by a rotation.
- `Lorentz.Vector.minkowskiForm_linearPolarization` : the linear polarizations are orthonormal for
  minus the Minkowski product.
- `Lorentz.Vector.minkowskiForm_transport_linearPolarization` : so are the linear polarizations
  carried to any other momentum.

## iii. Table of contents

- A. The linear polarizations
- B. The axial rotations rotate the polarizations
- C. Transport by two matrices with the same final momentum
- D. The linear polarizations are orthonormal

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The linear polarizations

-/

/-- The linear polarization along the transverse axis `i` of a photon of energy `E` moving along
the z axis, with `c` the speed of light. The axis `i = 0` is the x axis and `i = 1` the y axis.
It is the class of the unit vector along that axis, which satisfies the Lorenz condition. -/
noncomputable def linearPolarization (c : SpeedOfLight) (E : ℝ) (i : Fin 2) :
    PolarizationSpace (masslessMomentum c E (2 : Fin 3)) :=
  PolarizationSpace.mk (masslessMomentum c E (2 : Fin 3)) (basis (Sum.inr i.castSucc) : Vector)
    (minkowskiProduct_masslessMomentum_basis_inr_of_ne (Fin.castSucc_lt_last i).ne)

/-- The linear polarization along the transverse axis `i` is the class of the unit vector along
that axis. -/
lemma linearPolarization_eq_mk (c : SpeedOfLight) (E : ℝ) (i : Fin 2) :
    linearPolarization c E i =
      PolarizationSpace.mk (masslessMomentum c E (2 : Fin 3)) (basis (Sum.inr i.castSucc) : Vector)
      (minkowskiProduct_masslessMomentum_basis_inr_of_ne (Fin.castSucc_lt_last i).ne) := rfl

/-- The two linear polarizations are linearly independent: no nonzero combination of the unit
vectors along the x and y axes is a gauge mode, a multiple of the four-momentum. This holds for any
energy. -/
lemma linearIndependent_linearPolarization (c : SpeedOfLight) (E : ℝ) :
    LinearIndependent ℝ (linearPolarization c E) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ⟪masslessMomentum c E (2 : Fin 3),
      g 0 • (basis (Sum.inr 0) : Vector) + g 1 • basis (Sum.inr 1)⟫ₘ = 0 := by
    simp
  rw [Fin.sum_univ_two] at hg
  obtain ⟨a, ha⟩ := (mk_eq_zero_iff h).mp hg
  intro i
  have hi := congrArg (fun p : Vector => p (Sum.inr i.castSucc)) ha
  fin_cases i <;> simpa [basis_apply] using hi

/-- For nonzero energy, the two linear polarizations span the polarization space, so they form a
basis of it. A photon has exactly two independent polarization states. -/
lemma span_range_linearPolarization (hE : E ≠ 0) :
    Submodule.span ℝ (Set.range (linearPolarization c E)) = ⊤ :=
  (linearIndependent_linearPolarization c E).span_eq_top_of_card_eq_finrank (by
    rw [finrank_of_minkowskiProduct_self_eq_zero (masslessMomentum_ne_zero hE 2)
      (minkowskiProduct_masslessMomentum_self 2), Fintype.card_fin])

/-!

## B. The axial rotations rotate the polarizations

-/

/-- The axial rotation of the phase `w` turns the linear polarization along the x axis by the
angle of `w ^ 2`. It becomes `(w ^ 2).re` times the polarization along x plus `(w ^ 2).im` times
the polarization along y. For `w = exp(i θ / 2)` this is the rotation by the angle `θ` about the
direction of motion. -/
lemma littleGroupRep_axialRotation_linearPolarization_zero (hE : E ≠ 0) (w : Circle) :
    littleGroupRep (masslessMomentum c E (2 : Fin 3)) (axialRotation c hE w)
        (linearPolarization c E 0) =
      ((w : ℂ) ^ 2).re • linearPolarization c E 0 +
        ((w : ℂ) ^ 2).im • linearPolarization c E 1 := by
  rw [linearPolarization_eq_mk, linearPolarization_eq_mk, littleGroupRep_mk,
    ← mk_smul _ _ (by simp), ← mk_smul _ _ (by simp), ← mk_add _ _ (by simp)]
  exact mk_congr _ _ (toLorentzGroup_axialRotation_smul_basis_inr_zero hE w)

/-- The axial rotation of the phase `w` turns the linear polarization along the y axis by the
angle of `w ^ 2`. It becomes `-(w ^ 2).im` times the polarization along x plus `(w ^ 2).re` times
the polarization along y. -/
lemma littleGroupRep_axialRotation_linearPolarization_one (hE : E ≠ 0) (w : Circle) :
    littleGroupRep (masslessMomentum c E (2 : Fin 3)) (axialRotation c hE w)
        (linearPolarization c E 1) =
      (-((w : ℂ) ^ 2).im) • linearPolarization c E 0 +
        ((w : ℂ) ^ 2).re • linearPolarization c E 1 := by
  rw [linearPolarization_eq_mk, linearPolarization_eq_mk, littleGroupRep_mk,
    ← mk_smul _ _ (by simp), ← mk_smul _ _ (by simp), ← mk_add _ _ (by simp)]
  exact mk_congr _ _ (toLorentzGroup_axialRotation_smul_basis_inr_one hE w)

/-!

## C. Transport by two matrices with the same final momentum

-/

/-- Two `SL(2, ℂ)` matrices that take the momentum of a photon moving along the z axis to the same
momentum carry its linear polarization along the x axis to polarizations differing by a rotation
about the direction of motion. -/
lemma transport_linearPolarization_zero (hE : E ≠ 0) {A₁ A₂ : SL(2, ℂ)} {p : Vector 3}
    (B : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup)
    (hB : A₂ = A₁ * B) (h : toLorentzGroup A₁ • masslessMomentum c E (2 : Fin 3) = p)
    (h' : toLorentzGroup A₂ • masslessMomentum c E (2 : Fin 3) = p) :
    transport h' (linearPolarization c E 0) =
      ((helicityPhase c hE B : ℂ) ^ 2).re • transport h (linearPolarization c E 0) +
        ((helicityPhase c hE B : ℂ) ^ 2).im • transport h (linearPolarization c E 1) := by
  rw [transport_eq_comp_littleGroupRep B hB h h', LinearMap.comp_apply,
    littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase hE B,
    littleGroupRep_axialRotation_linearPolarization_zero, map_add, map_smul, map_smul]

/-- Two `SL(2, ℂ)` matrices that take the momentum of a photon moving along the z axis to the same
momentum carry its linear polarization along the y axis to polarizations differing by a rotation
about the direction of motion. -/
lemma transport_linearPolarization_one (hE : E ≠ 0) {A₁ A₂ : SL(2, ℂ)} {p : Vector 3}
    (B : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup)
    (hB : A₂ = A₁ * B) (h : toLorentzGroup A₁ • masslessMomentum c E (2 : Fin 3) = p)
    (h' : toLorentzGroup A₂ • masslessMomentum c E (2 : Fin 3) = p) :
    transport h' (linearPolarization c E 1) =
      (-((helicityPhase c hE B : ℂ) ^ 2).im) • transport h (linearPolarization c E 0) +
        ((helicityPhase c hE B : ℂ) ^ 2).re • transport h (linearPolarization c E 1) := by
  rw [transport_eq_comp_littleGroupRep B hB h h', LinearMap.comp_apply,
    littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase hE B,
    littleGroupRep_axialRotation_linearPolarization_one, map_add, map_smul, map_smul]

/-!

## D. The linear polarizations are orthonormal

-/

/-- The two linear polarizations of a photon moving along the z axis are orthonormal for minus the
Minkowski product of polarizations. -/
lemma minkowskiForm_linearPolarization (i j : Fin 2) :
    minkowskiForm _ (linearPolarization c E i) (linearPolarization c E j) =
      -(if i = j then 1 else 0) := by
  rw [linearPolarization_eq_mk, linearPolarization_eq_mk, minkowskiForm_mk,
    minkowskiProduct_basis_inr_left, spatialPart_basis_inr, PiLp.ofLp_single, Pi.single_apply]
  simp only [Fin.castSucc_inj]

/-- The two linear polarizations of a photon moving along the z axis, carried to another momentum
`p` by a Lorentz transformation `Λ`, are orthonormal for minus the Minkowski product of
polarizations at `p`. -/
lemma minkowskiForm_transport_linearPolarization {Λ : LorentzGroup 3} {p : Vector 3}
    (h : Λ • masslessMomentum c E (2 : Fin 3) = p) (i j : Fin 2) :
    minkowskiForm p (transport h (linearPolarization c E i))
      (transport h (linearPolarization c E j)) = -(if i = j then 1 else 0) := by
  rw [minkowskiForm_transport, minkowskiForm_linearPolarization]

end Vector

end Lorentz
