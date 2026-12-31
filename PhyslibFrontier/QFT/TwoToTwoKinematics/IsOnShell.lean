/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Tactic.Variable
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Mandelstam
public import PhyslibFrontier.QFT.TwoToTwoKinematics.OfRealImaginary
public import Physlib.Relativity.SpeedOfLight
/-!

# On-shell kinematics

## i. Overview

The particles that enter or leave a scattering process are free particles. So the four-momentum of
a particle of mass `m` satisfies `⟪k, k⟫ₘ = (m c)²`, where `c` is the speed of light. The kinematics
of the process are on shell when this holds for each of the four particles.

For crossing we allow complex four-momenta but keep the masses real. We extend the Minkowski
product bilinearly, without complex conjugation. The real mass shell is exactly the restriction
of this complex mass shell to real four-momenta.

For real four-momenta the condition does not see the sign of the energy. It is the same for a
particle in the initial
state and for its antiparticle in the final state. So the three processes related by crossing have
the same on-shell condition. They differ only in the signs of the energies, which are the subject of
the file `PhysicalRegion.lean`.

For on-shell kinematics the sum of the three Mandelstam variables is fixed by the masses. The
Mandelstam variables and masses together determine the Minkowski product of any two
four-momenta.

## ii. Key results

- `TwoToTwoKinematics.IsOnShell` : each of the four particles is on shell.
- `TwoToTwoKinematics.isOnShell_map_ofReal_iff` : real four-momenta satisfy the complex
  mass-shell equations exactly when they satisfy the real ones.
- `TwoToTwoKinematics.perm_smul_isOnShell_iff` : relabelling the particles relabels the masses.
- `TwoToTwoKinematics.lorentzGroup_smul_isOnShell_iff` : the on-shell condition is Lorentz
  invariant.
- `TwoToTwoKinematics.IsOnShell.sum_mandelstam` : the sum of the three Mandelstam variables is the
  sum of `(m i * c)²` over the four particles, with masses `m i` and the speed of light `c`.

## iii. Table of contents

- A. The on-shell condition
- B. Relabellings and Lorentz transformations
- C. The Mandelstam variables
- D. Real equations for the complex mass shell

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I, paragraph Conventions, the mass-shell
  conditions on incoming four-momenta with the mostly minus metric.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1>. [ref: mizera2021_crossing]
* Wikipedia, Mandelstam variables, section Sum, the sum of the three variables.
  <https://en.wikipedia.org/wiki/Mandelstam_variables#Sum>. [ref: wikipedia_mandelstam_variables]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.Vector HasMinkowskiProduct

/-!

## A. The on-shell condition

-/

/-- The four-momentum space `V` has an `R`-valued Minkowski product, and real mass-shell
values can be mapped into `R`. -/
@[variable_alias]
private structure FourMomentumSpace (V R : Type*) [CommRing R] [Algebra ℝ R] [AddCommGroup V]
    [Module R V] [HasMinkowskiProduct V R]

variable {R V : Type*}

variable? [FourMomentumSpace V R] =>
  [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module R V] [HasMinkowskiProduct V R]

/-- The kinematics are on shell when each particle's four-momentum has Minkowski square
`(m i * c.val) ^ 2`, where `m i` is the real mass of particle `i` and `c` is the speed of light.
The map `algebraMap ℝ R` sends this real value into the scalar ring `R` of the Minkowski product. -/
def IsOnShell (K : TwoToTwoKinematics V)
    (c : SpeedOfLight) (m : Fin 4 → ℝ) : Prop :=
  ∀ i, minkowskiForm (K.momentum i) (K.momentum i) = algebraMap ℝ R ((m i * c.val) ^ 2)

variable {P : TwoToTwoKinematics V}
variable {d : ℕ} {K : TwoToTwoKinematics (Vector d)} {c : SpeedOfLight} {m : Fin 4 → ℝ}

lemma isOnShell_iff_minkowskiForm :
    P.IsOnShell c m ↔ ∀ i, minkowskiForm (P.momentum i) (P.momentum i) =
      algebraMap ℝ R ((m i * c.val) ^ 2) := Iff.rfl

/-- Complex kinematics are on shell exactly when each four-momentum has Minkowski square equal
to the square of the product of the particle’s real mass and the speed of light. -/
lemma isOnShell_iff_complexVector_minkowskiProduct
    {Q : TwoToTwoKinematics ComplexVector} :
    Q.IsOnShell c m ↔ ∀ i, ComplexVector.minkowskiProduct (Q.momentum i) (Q.momentum i) =
      (((m i * c.val) ^ 2 : ℝ) : ℂ) := Iff.rfl

/-- The kinematics are on shell when the four-momentum of each particle has the Minkowski square
given by its mass. -/
lemma isOnShell_iff :
    K.IsOnShell c m ↔ ∀ i, ⟪K.momentum i, K.momentum i⟫ₘ = (m i * c.val) ^ 2 := Iff.rfl

/-- For on-shell kinematics, the four-momentum of the particle `i` has the Minkowski square given by
its mass `m i`. -/
lemma IsOnShell.minkowskiProduct_momentum_self (hK : K.IsOnShell c m) (i : Fin 4) :
    ⟪K.momentum i, K.momentum i⟫ₘ = (m i * c.val) ^ 2 := hK i

/-- Real four-momenta satisfy the complex mass-shell equations after embedding if and only if
they satisfy the real mass-shell equations before embedding. -/
@[simp]
lemma isOnShell_map_ofReal_iff {K : TwoToTwoKinematics (Vector 3)} :
    (K.map ComplexVector.ofReal).IsOnShell c m ↔ K.IsOnShell c m := by
  simp only [isOnShell_iff_complexVector_minkowskiProduct, map_momentum,
    ComplexVector.minkowskiProduct_ofReal, Complex.ofReal_inj, isOnShell_iff]

/-!

## B. Relabellings and Lorentz transformations

-/

/-- The kinematics relabelled by the permutation `σ` are on shell for the masses `m` exactly when
the original kinematics are on shell with the mass `m (σ i)` for each particle `i`. -/
lemma perm_smul_isOnShell_iff (σ : Equiv.Perm (Fin 4)) :
    (σ • P).IsOnShell c m ↔ P.IsOnShell c (m ∘ σ) := by
  rw [isOnShell_iff_minkowskiForm, isOnShell_iff_minkowskiForm, ← σ.forall_congr_right]
  simp only [perm_smul_momentum_apply, Function.comp_apply]

/-- All inertial observers agree on whether the kinematics are on shell. -/
@[simp]
lemma lorentzGroup_smul_isOnShell_iff (Λ : LorentzGroup d) :
    (Λ • K).IsOnShell c m ↔ K.IsOnShell c m := by
  simp only [isOnShell_iff, lorentzGroup_smul_momentum, minkowskiProduct_invariant]

/-!

## C. The Mandelstam variables

-/

/-- On the real or complex mass shell the particle masses fix the sum of the three
Mandelstam variables. -/
lemma IsOnShell.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three
    (hP : P.IsOnShell c m) :
    P.mandelstam 0 1 + P.mandelstam 0 2 + P.mandelstam 0 3 =
      algebraMap ℝ R (∑ i, (m i * c.val) ^ 2) := by
  rw [P.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three, map_sum]
  exact Finset.sum_congr rfl fun i _ => hP i

/-- For two on-shell particles, their masses and Mandelstam invariant determine the Minkowski
product of their real or complex four-momenta. -/
lemma IsOnShell.two_mul_minkowskiForm_momentum (hP : P.IsOnShell c m) (i j : Fin 4) :
    2 * minkowskiForm (P.momentum i) (P.momentum j) = P.mandelstam i j -
      algebraMap ℝ R ((m i * c.val) ^ 2) - algebraMap ℝ R ((m j * c.val) ^ 2) := by
  simp only [mandelstam_eq_minkowskiForm, map_add, LinearMap.add_apply, hP i, hP j,
    isSymm_minkowskiForm.eq (P.momentum j) (P.momentum i)]
  ring

/-- For on-shell kinematics, the Mandelstam variables `s`, `t` and `u` add up to the sum of
`(m i * c)²` over the four particles, with masses `m i` and the speed of light `c`. -/
lemma IsOnShell.sum_mandelstam (hK : K.IsOnShell c m) :
    K.mandelstam 0 1 + K.mandelstam 0 2 + K.mandelstam 0 3 = ∑ i, (m i * c.val) ^ 2 :=
  hK.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three

/-- For on-shell kinematics, the masses and Mandelstam invariant of particles `i` and `j`
determine the Minkowski product of their four-momenta. -/
lemma IsOnShell.two_mul_minkowskiProduct_momentum (hK : K.IsOnShell c m) (i j : Fin 4) :
    2 * ⟪K.momentum i, K.momentum j⟫ₘ =
      K.mandelstam i j - (m i * c.val) ^ 2 - (m j * c.val) ^ 2 :=
  hK.two_mul_minkowskiForm_momentum i j

variable {Z W : TwoToTwoKinematics ComplexVector}

/-- At fixed masses, matching the Mandelstam variables `s` and `t` fixes the third
Mandelstam variable `u`. -/
lemma IsOnShell.mandelstam_zero_three_eq_of_mandelstam_eq (hZ : Z.IsOnShell c m)
    (hW : W.IsOnShell c m) (hs : Z.mandelstam 0 1 = W.mandelstam 0 1)
    (ht : Z.mandelstam 0 2 = W.mandelstam 0 2) : Z.mandelstam 0 3 = W.mandelstam 0 3 := by
  have h := hZ.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three.trans
    hW.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three.symm
  rw [hs, ht] at h
  exact add_left_cancel h

/-- Two on-shell configurations with the same masses and Mandelstam variables `s` and `t`
have identical Minkowski products between all external momenta. -/
lemma IsOnShell.minkowskiProduct_eq_of_mandelstam_eq (hZ : Z.IsOnShell c m)
    (hW : W.IsOnShell c m) (hs : Z.mandelstam 0 1 = W.mandelstam 0 1)
    (ht : Z.mandelstam 0 2 = W.mandelstam 0 2) (i j : Fin 4) :
    ComplexVector.minkowskiProduct (Z.momentum i) (Z.momentum j) =
      ComplexVector.minkowskiProduct (W.momentum i) (W.momentum j) := by
  by_cases hij : i = j
  · subst j
    exact (hZ i).trans (hW i).symm
  have hu := hZ.mandelstam_zero_three_eq_of_mandelstam_eq hW hs ht
  have he : Z.mandelstam i j = W.mandelstam i j := by
    have ordered : ∀ a b : Fin 4, a < b → Z.mandelstam a b = W.mandelstam a b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        simp [← mandelstam_zero_one_eq_mandelstam_two_three,
          ← mandelstam_zero_two_eq_mandelstam_one_three,
          ← mandelstam_zero_three_eq_mandelstam_one_two, hs, ht, hu]
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered i j h
    rw [Z.mandelstam_comm, W.mandelstam_comm, ordered j i h]
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  have hz := hZ.two_mul_minkowskiForm_momentum i j
  have hw := hW.two_mul_minkowskiForm_momentum i j
  rw [he] at hz
  exact hz.trans hw.symm

/-!

## D. Real equations for the complex mass shell

For each particle the imaginary momentum must be Minkowski-orthogonal to the real momentum.
This removes the diagonal terms from the imaginary part of each Mandelstam invariant.

-/

open ComplexVector

/-- Complex kinematics are on shell exactly when each particle’s four-momentum has
Minkowski-orthogonal real and imaginary parts and the Minkowski square of the real part
minus that of the imaginary part equals the squared mass times the squared speed of light. -/
lemma isOnShell_iff_realPart_imaginaryPart : Z.IsOnShell c m ↔ ∀ i,
    ⟪realPart (Z.momentum i), realPart (Z.momentum i)⟫ₘ -
      ⟪imaginaryPart (Z.momentum i), imaginaryPart (Z.momentum i)⟫ₘ =
      (m i * c.val) ^ 2 ∧ ⟪realPart (Z.momentum i), imaginaryPart (Z.momentum i)⟫ₘ = 0 := by
  simp only [isOnShell_iff_complexVector_minkowskiProduct,
    ComplexVector.minkowskiProduct_self_eq_ofReal_iff]

/-- The conserved real and imaginary momenta give on-shell complex kinematics exactly when,
for each particle `i`, the two momenta are Minkowski-orthogonal and the Minkowski square of
the real momentum minus that of the imaginary momentum equals `(m i * c.val) ^ 2` for mass
`m i` and speed of light `c`. -/
lemma isOnShell_ofRealImaginary_iff (P Q : TwoToTwoKinematics (Vector 3)) :
    (ofRealImaginary P Q).IsOnShell c m ↔ ∀ i,
      ⟪P.momentum i, P.momentum i⟫ₘ - ⟪Q.momentum i, Q.momentum i⟫ₘ = (m i * c.val) ^ 2 ∧
        ⟪P.momentum i, Q.momentum i⟫ₘ = 0 := by
  simp [isOnShell_iff_realPart_imaginaryPart, ofRealImaginary_momentum]

/-- On shell the real and imaginary parts of each four-momentum are Minkowski-orthogonal. -/
lemma IsOnShell.minkowskiProduct_realPart_imaginaryPart_eq_zero (hZ : Z.IsOnShell c m) (i : Fin 4) :
    ⟪realPart (Z.momentum i), imaginaryPart (Z.momentum i)⟫ₘ = 0 :=
  (isOnShell_iff_realPart_imaginaryPart.mp hZ i).2

/-- On shell the imaginary part of a Mandelstam invariant is twice the sum of the Minkowski
products pairing the real part of each particle’s four-momentum with the imaginary part of
the other particle’s four-momentum. -/
lemma IsOnShell.mandelstam_im (hZ : Z.IsOnShell c m) (i j : Fin 4) :
    (Z.mandelstam i j).im = 2 * (⟪realPart (Z.momentum i), imaginaryPart (Z.momentum j)⟫ₘ +
      ⟪realPart (Z.momentum j), imaginaryPart (Z.momentum i)⟫ₘ) := by
  rw [TwoToTwoKinematics.mandelstam_im, map_add realPart, map_add imaginaryPart,
    map_add (Vector.minkowskiProduct _),
    Vector.minkowskiProduct_symm _ (imaginaryPart (Z.momentum i)),
    Vector.minkowskiProduct_symm _ (imaginaryPart (Z.momentum j)),
    map_add (Vector.minkowskiProduct _), map_add (Vector.minkowskiProduct _)]
  simp only [Vector.minkowskiProduct_symm (imaginaryPart _),
    hZ.minkowskiProduct_realPart_imaginaryPart_eq_zero,
    zero_add, add_zero]
  ring

end TwoToTwoKinematics
