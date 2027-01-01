/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Basic
public import PhyslibFrontier.Relativity.Tensors.HasMinkowskiProduct
/-!

# The Mandelstam invariants

## i. Overview

The scattering amplitude of a two-particle process is the same for every inertial observer. So it
can only depend on the four-momenta through Lorentz invariant quantities. These are the Mandelstam
invariants. The Mandelstam invariant of two of the four particles is the Minkowski product of
their total four-momentum with itself.

The invariants are defined for any momentum space with a Minkowski product, so one definition
serves real and complex four-momenta. The complex invariants are needed because crossing symmetry
says that the three amplitudes are boundary values of one analytic function of `s`, `t` and `u`.

All four-momenta are counted as incoming, and the particles are labelled `0`, `1`, `2` and `3`.
The Mandelstam variables `s`, `t` and `u` are `K.mandelstam 0 1`, `K.mandelstam 0 2` and
`K.mandelstam 0 3` for the kinematics `K`. Conservation of four-momentum gives each of them a
second form, for example `K.mandelstam 0 1 = K.mandelstam 2 3`. The three add up to the sum of the
Minkowski products of the four four-momenta with themselves. For particles on their mass shells
this sum is fixed by the masses, so only two of the three variables are independent.

For incoming four-momenta `p₁`, `p₂` and outgoing four-momenta `p₃`, `p₄` we recover the usual
forms, those of the Wikipedia article Mandelstam variables. The variable `s` is
`⟪p₁ + p₂, p₁ + p₂⟫ₘ`, the variable `t` is `⟪p₁ - p₃, p₁ - p₃⟫ₘ` and the variable `u` is
`⟪p₁ - p₄, p₁ - p₄⟫ₘ`. The time component of a four-momentum is the energy divided by the speed of
light. So `s` is the square of the total energy in the centre-of-mass frame, divided by the square
of the speed of light.

Crossing relabels the particles. Exchanging the labels `1` and `2` exchanges `s` and `t` and
keeps `u`. This is why the amplitudes of the three processes related by crossing can be values
of one function of `s`, `t` and `u`.

## ii. Key results

- `TwoToTwoKinematics.mandelstam` : the Mandelstam invariant of two of the four particles.
- `TwoToTwoKinematics.momentumSquare` : the Minkowski square of the four-momentum of a particle.
- `TwoToTwoKinematics.mandelstam_zero_one_eq_mandelstam_two_three` : conservation of four-momentum
  gives the Mandelstam variable `s` from either pair of particles.
- `TwoToTwoKinematics.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three` :
  the sum of the three Mandelstam variables.
- `TwoToTwoKinematics.swap_smul_mandelstam` : crossing exchanges two Mandelstam variables.
- `TwoToTwoKinematics.lorentzGroup_smul_mandelstam` : the Mandelstam invariants are Lorentz
  invariant.
- `TwoToTwoKinematics.ofIncomingOutgoing_mandelstam_zero_two` : for incoming `p₁`, `p₂` and
  outgoing `p₃`, `p₄`, the Mandelstam variable `t` is `⟪p₁ - p₃, p₁ - p₃⟫ₘ`.
- `TwoToTwoKinematics.mandelstam_map_ofReal` : for real four-momenta the complex invariants are
  the real ones.

## iii. Table of contents

- A. The Mandelstam invariants
- B. Conservation of four-momentum
- C. Crossing
- D. Lorentz invariance
- E. Incoming and outgoing four-momenta
- F. Real and complex four-momenta

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  amplitudes of the three processes as one function of `s`, `t` and `u`.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]
* Mizera, Crossing symmetry in the planar limit, section II.D, the Mandelstam invariants of
  four incoming four-momenta. The reference calls `u` what is `t` here, and conversely.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S2.SS4>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section IV.A.1, the Mandelstam invariants along
  a path through complex four-momenta.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]
* Wikipedia, Mandelstam variables, introduction, the definitions of `s`, `t` and `u` for two
  incoming and two outgoing particles, with the mostly minus metric. It credits the variables to
  Mandelstam (1958).
  <https://en.wikipedia.org/wiki/Mandelstam_variables>. [ref: wikipedia_mandelstam_variables]
* S. Mandelstam, Determination of the Pion-Nucleon Scattering Amplitude from Dispersion Relations
  and Unitarity. General Theory, Phys. Rev. 112 (1958), pp. 1344–1360, abstract, the scattering
  amplitude as an analytic function of the energy and the momentum transfer.
  <https://journals.aps.org/pr/abstract/10.1103/PhysRev.112.1344>. [ref: mandelstam_1958]
* Wikipedia, Mandelstam variables, section Sum, the sum of the three variables.
  <https://en.wikipedia.org/wiki/Mandelstam_variables#Sum>. [ref: wikipedia_mandelstam_variables]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.Vector HasMinkowskiProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [HasMinkowskiProduct V R]
  (K : TwoToTwoKinematics V) {d : ℕ}

/-!

## A. The Mandelstam invariants

-/

/-- The Mandelstam invariant of the particles `i` and `j`, the Minkowski product of their total
four-momentum with itself. All four-momenta are counted as incoming. The Mandelstam variables
`s`, `t` and `u`, introduced by Mandelstam (1958), are the invariants of the particle pairs
`0, 1`, `0, 2` and `0, 3`. -/
noncomputable def mandelstam (i j : Fin 4) : R :=
  minkowskiForm (K.momentum i + K.momentum j) (K.momentum i + K.momentum j)

/-- The Minkowski square of the four-momentum of a particle, its mass square when on shell. -/
noncomputable def momentumSquare (i : Fin 4) : R :=
  minkowskiForm (K.momentum i) (K.momentum i)

/-- The Mandelstam invariant of two particles is the Minkowski product of their total
four-momentum with itself, in any momentum space with a Minkowski product. -/
lemma mandelstam_eq_minkowskiForm (i j : Fin 4) : K.mandelstam i j =
    minkowskiForm (K.momentum i + K.momentum j) (K.momentum i + K.momentum j) := rfl

/-- For real four-momenta, the Mandelstam invariant of two particles is the Minkowski product of
their total four-momentum with itself. -/
lemma mandelstam_eq_minkowskiProduct (K : TwoToTwoKinematics (Vector d)) (i j : Fin 4) :
    K.mandelstam i j = ⟪K.momentum i + K.momentum j, K.momentum i + K.momentum j⟫ₘ := rfl

/-- The Mandelstam invariant of two particles does not depend on their order. -/
lemma mandelstam_comm (i j : Fin 4) : K.mandelstam i j = K.mandelstam j i := by
  rw [mandelstam_eq_minkowskiForm, mandelstam_eq_minkowskiForm, _root_.add_comm]

/-- The Mandelstam invariant of two particles with real four-momenta in terms of the Minkowski
products of these. -/
lemma mandelstam_eq_minkowskiProduct_self_add_two_mul_minkowskiProduct_add_minkowskiProduct_self
    (K : TwoToTwoKinematics (Vector d)) (i j : Fin 4) : K.mandelstam i j =
      ⟪K.momentum i, K.momentum i⟫ₘ + 2 * ⟪K.momentum i, K.momentum j⟫ₘ +
        ⟪K.momentum j, K.momentum j⟫ₘ :=
  minkowskiProduct_add_self _ _

/-!

## B. Conservation of four-momentum

-/

/-- The Mandelstam variable `s` is the same for the particles `0` and `1` as for the particles
`2` and `3`, by conservation of four-momentum. -/
lemma mandelstam_zero_one_eq_mandelstam_two_three : K.mandelstam 0 1 = K.mandelstam 2 3 := by
  simp only [mandelstam_eq_minkowskiForm, K.momentum_zero_add_momentum_one, map_neg,
    LinearMap.neg_apply, neg_neg]

/-- The Mandelstam variable `t` is the same for the particles `0` and `2` as for the particles
`1` and `3`, by conservation of four-momentum. -/
lemma mandelstam_zero_two_eq_mandelstam_one_three : K.mandelstam 0 2 = K.mandelstam 1 3 := by
  simp only [mandelstam_eq_minkowskiForm, K.momentum_zero_add_momentum_two, map_neg,
    LinearMap.neg_apply, neg_neg]

/-- The Mandelstam variable `u` is the same for the particles `0` and `3` as for the particles
`1` and `2`, by conservation of four-momentum. -/
lemma mandelstam_zero_three_eq_mandelstam_one_two : K.mandelstam 0 3 = K.mandelstam 1 2 := by
  simp only [mandelstam_eq_minkowskiForm, K.momentum_zero_add_momentum_three, map_neg,
    LinearMap.neg_apply, neg_neg]

/-- The three Mandelstam variables `s`, `t` and `u` add up to the sum of the Minkowski products
of the four four-momenta with themselves. -/
lemma mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three :
    K.mandelstam 0 1 + K.mandelstam 0 2 + K.mandelstam 0 3 =
      ∑ i, minkowskiForm (K.momentum i) (K.momentum i) := by
  have hsum : K.momentum 0 + K.momentum 1 + K.momentum 2 + K.momentum 3 = 0 := by
    rw [← Fin.sum_univ_four, K.sum_momentum]
  have hl : minkowskiForm (K.momentum 0 + K.momentum 1 + K.momentum 2 + K.momentum 3)
      (K.momentum 0) = 0 := by
    rw [hsum, map_zero, LinearMap.zero_apply]
  have hr : minkowskiForm (K.momentum 0)
      (K.momentum 0 + K.momentum 1 + K.momentum 2 + K.momentum 3) = 0 := by
    rw [hsum, map_zero]
  simp only [map_add, LinearMap.add_apply] at hl hr
  simp only [mandelstam_eq_minkowskiForm, map_add, LinearMap.add_apply, Fin.sum_univ_four]
  linear_combination hl + hr

/-!

## C. Crossing

-/

/-- After relabelling by the permutation `σ`, the Mandelstam invariant of the particles `i` and
`j` is the one that the particles `σ⁻¹ i` and `σ⁻¹ j` had before. -/
lemma perm_smul_mandelstam (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (σ • K).mandelstam i j = K.mandelstam (σ⁻¹ i) (σ⁻¹ j) := rfl

/-- Relabelling by the permutation `σ` gives the Mandelstam invariant of the particles `i` and
`j` to the particles `σ i` and `σ j`. -/
@[simp]
lemma perm_smul_mandelstam_apply (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (σ • K).mandelstam (σ i) (σ j) = K.mandelstam i j := by
  rw [mandelstam_eq_minkowskiForm, perm_smul_momentum_apply, perm_smul_momentum_apply,
    mandelstam_eq_minkowskiForm]

/-- Exchanging the labels `a` and `b` of two particles turns the Mandelstam invariant of a third
particle `i` with `a` into the one it had with `b`. -/
lemma swap_smul_mandelstam {i a b : Fin 4} (hia : i ≠ a) (hib : i ≠ b) :
    (Equiv.swap a b • K).mandelstam i a = K.mandelstam i b := by
  have h := K.perm_smul_mandelstam_apply (Equiv.swap a b) i b
  rwa [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_right] at h

/-- Exchanging the labels `a` and `b` of two particles does not change the Mandelstam invariant
of two other particles `i` and `j`. -/
lemma swap_smul_mandelstam_of_ne {i j a b : Fin 4} (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a)
    (hjb : j ≠ b) : (Equiv.swap a b • K).mandelstam i j = K.mandelstam i j := by
  have h := K.perm_smul_mandelstam_apply (Equiv.swap a b) i j
  rwa [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb] at h

/-!

## D. Lorentz invariance

-/

/-- A Lorentz transformation of the four four-momenta does not change the Mandelstam
invariants. -/
@[simp]
lemma lorentzGroup_smul_mandelstam (K : TwoToTwoKinematics (Vector d)) (Λ : LorentzGroup d)
    (i j : Fin 4) : (Λ • K).mandelstam i j = K.mandelstam i j := by
  rw [mandelstam_eq_minkowskiProduct, lorentzGroup_smul_momentum, lorentzGroup_smul_momentum,
    ← Lorentz.Vector.smul_add, minkowskiProduct_invariant, mandelstam_eq_minkowskiProduct]

/-!

## E. Incoming and outgoing four-momenta

-/

variable {p₁ p₂ p₃ p₄ : Vector d} {h : p₁ + p₂ = p₃ + p₄}

/-- For incoming four-momenta `p₁`, `p₂` and outgoing four-momenta `p₃`, `p₄`, the Mandelstam
variable `s` is the Minkowski product of the total incoming four-momentum with itself. -/
lemma ofIncomingOutgoing_mandelstam_zero_one :
    (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).mandelstam 0 1 = ⟪p₁ + p₂, p₁ + p₂⟫ₘ := rfl

/-- For incoming four-momenta `p₁`, `p₂` and outgoing four-momenta `p₃`, `p₄`, the Mandelstam
variable `t` is the Minkowski product with itself of the four-momentum transferred from the
first incoming particle to the first outgoing particle. -/
lemma ofIncomingOutgoing_mandelstam_zero_two :
    (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).mandelstam 0 2 = ⟪p₁ - p₃, p₁ - p₃⟫ₘ := by
  rw [mandelstam_eq_minkowskiProduct, ofIncomingOutgoing_momentum_zero,
    ofIncomingOutgoing_momentum_two, ← _root_.sub_eq_add_neg]

/-- For incoming four-momenta `p₁`, `p₂` and outgoing four-momenta `p₃`, `p₄`, the Mandelstam
variable `u` is the Minkowski product with itself of the four-momentum transferred from the
first incoming particle to the second outgoing particle. -/
lemma ofIncomingOutgoing_mandelstam_zero_three :
    (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).mandelstam 0 3 = ⟪p₁ - p₄, p₁ - p₄⟫ₘ := by
  rw [mandelstam_eq_minkowskiProduct, ofIncomingOutgoing_momentum_zero,
    ofIncomingOutgoing_momentum_three, ← _root_.sub_eq_add_neg]

/-!

## F. Real and complex four-momenta

-/

/-- For real four-momenta, the complex Mandelstam invariants are the real ones. -/
@[simp]
lemma mandelstam_map_ofReal (K : TwoToTwoKinematics (Vector 3)) (i j : Fin 4) :
    (K.map ComplexVector.ofReal).mandelstam i j = K.mandelstam i j := by
  rw [mandelstam_eq_minkowskiForm, map_momentum, map_momentum, ← map_add,
    minkowskiForm_complexVector_apply, ComplexVector.minkowskiProduct_ofReal,
    mandelstam_eq_minkowskiProduct]

open ComplexVector

variable (Z : TwoToTwoKinematics ComplexVector) (i j : Fin 4)

/-- For complex four-momenta, the Mandelstam invariant of two particles is the complex Minkowski
product of their total four-momentum with itself. -/
lemma mandelstam_eq_complexVector_minkowskiProduct :
    Z.mandelstam i j = minkowskiProduct (Z.momentum i + Z.momentum j)
      (Z.momentum i + Z.momentum j) := by
  rw [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply]

/-- For complex four-momenta, the Minkowski square of the total momentum of particles `0` and `1`
is the Mandelstam variable `s`. -/
lemma minkowskiProduct_self_totalMomentum :
    ComplexVector.minkowskiProduct Z.totalMomentum Z.totalMomentum = Z.mandelstam 0 1 := rfl

lemma momentumSquare_eq_complexVector_minkowskiProduct :
    Z.momentumSquare i = ComplexVector.minkowskiProduct (Z.momentum i) (Z.momentum i) := rfl

/-- The real part of a Mandelstam invariant is the difference of the invariants of the real
and imaginary momenta. -/
lemma mandelstam_re : (Z.mandelstam i j).re =
    (Z.map realPart).mandelstam i j - (Z.map imaginaryPart).mandelstam i j := by
  rw [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply,
    ComplexVector.minkowskiProduct_re, mandelstam_eq_minkowskiProduct,
    mandelstam_eq_minkowskiProduct]
  simp only [map_add, map_momentum]

/-- The imaginary part of a Mandelstam invariant is twice the Minkowski product of the
real and imaginary parts of the sum of the two four-momenta. -/
lemma mandelstam_im : (Z.mandelstam i j).im =
    2 * ⟪realPart (Z.momentum i + Z.momentum j), imaginaryPart (Z.momentum i + Z.momentum j)⟫ₘ := by
  rw [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply,
    ComplexVector.minkowskiProduct_self_im]

/-- A Mandelstam invariant is real exactly when the real and imaginary parts of the sum
of the two four-momenta are Minkowski-orthogonal. -/
lemma mandelstam_im_eq_zero_iff : (Z.mandelstam i j).im = 0 ↔
    ⟪realPart (Z.momentum i + Z.momentum j), imaginaryPart (Z.momentum i + Z.momentum j)⟫ₘ = 0 := by
  rw [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply,
    ComplexVector.minkowskiProduct_self_im_eq_zero_iff]

end TwoToTwoKinematics
