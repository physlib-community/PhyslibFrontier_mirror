/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Intertwining
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.Commutator
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.LittleGroupEquiv
/-!

# The helicity representations of the massless little group

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` consists
of the matrices `!![star w, 0; z, w]` with `‖w‖ = 1` and `z` any complex number. The phase `w` is
the helicity phase (`Lorentz.Vector.helicityPhase`). The matrices with `w = 1` are the null
rotations, and the diagonal matrices are the axial rotations, which lift the rotations about the
direction of motion.

In this module we define the helicity representations. For an integer `n`, the little group acts
on the complex numbers by multiplication with `w ^ n`. The null rotations act trivially. The axial
rotation of the phase `exp(i θ / 2)` lifts the rotation by the angle `θ` about the direction of
motion, and acts by `exp(i n θ / 2)`. A state of helicity `λ` picks up the phase `exp(-i λ θ)`
under this rotation. So the representation describes a massless particle of helicity `-n / 2`.
The photon has `n = ± 2`, the two helicities `∓ 1`. A neutrino of definite helicity has
`n = ± 1`, and the graviton `n = ± 4`.

These representations are one-dimensional, continuous, unitary and irreducible. Different integers
give different representations. The rotation by `2 π` lifts to the matrix `-1`, which acts by
`(-1) ^ n`. So half-integer helicities, odd `n`, are only representations of the double cover
`SL(2, ℂ)`, not of the Lorentz group.

Every representation on which the null rotations act trivially depends only on the helicity
phase (`Lorentz.Vector.representation_apply_eq_representation_axialRotation_helicityPhase`). Every
continuous representation on the complex numbers is a helicity representation for exactly one
integer `n`. Neither unitarity nor trivial action of the null rotations needs to be assumed.
More generally, consider continuous irreducible representations on finite-dimensional complex
spaces. Those with trivial null rotations are equivalent to exactly one helicity representation.
The equivalences here are complex linear. For unitary representations the condition on the null
rotations is automatic. So every continuous irreducible finite-dimensional unitary representation
is equivalent to exactly one helicity representation. Every nonzero continuous finite-dimensional
unitary representation contains a state of definite helicity. This is Wigner's
classification of the massless particles of definite helicity: the helicity is quantized in
half-integers.

A general continuous finite-dimensional unitary representation may describe several helicities at
once, for example both helicities of the photon. It has an orthonormal basis of states of definite
helicity. So it is equivalent to a direct sum of helicity representations, one for each basis
state. The number of basis states of each helicity is the dimension of the space of states of that
helicity. So the helicity content does not depend on the choice of basis. States of different
helicity are orthogonal. The whole space is the orthogonal direct sum of the spaces of states of
definite helicity.

Inducing a helicity representation to the Poincaré cover, with
`Lorentz.ISL2C.inducedRepresentation`, gives the one-particle states of a massless particle of
definite helicity.

Parity acts on the little group through `Lorentz.SL2C.parityLittleGroupEquiv`. It turns the
helicity representation for `n` into the one for `-n`, so parity reverses the helicity. The
little-group element that parity applied twice gives acts by the sign `(-1) ^ n`.

## ii. Key results

- `Lorentz.Vector.helicityRepresentation` : the helicity representation of the lifted massless
  little group for the integer `n`, multiplication by the `n`-th power of the helicity phase.
- `Lorentz.Vector.helicityRepresentation_neg_two_mul_apply` : the action for the label `-2 s`,
  that of a circularly polarized photon, in terms of the square of the helicity phase.
- `Lorentz.Vector.helicityRepresentation_neg_two_mul_apply_mul_add` : this action turns the two
  linear polarizations of the photon.
- `Lorentz.Vector.helicityRepresentation_nullRotation` : the null rotations act trivially.
- `Lorentz.Vector.helicityRepresentation_axialRotation_circleExp` : the lifted rotation by the
  angle `θ` about the direction of motion acts by `exp(i n θ / 2)`, so the helicity is `-n / 2`.
- `Lorentz.Vector.helicityRepresentation_axialRotation_neg_one` : the lifted rotation by `2 π` acts
  by `(-1) ^ n`.
- `Lorentz.Vector.norm_helicityRepresentation_apply` : the helicity representations are unitary.
- `Lorentz.Vector.helicityRepresentation_injective` : different integers give different
  representations.
- `Lorentz.Vector.isIrreducible_helicityRepresentation` : the helicity representations are
  irreducible.
- `Lorentz.Vector.existsUnique_eq_helicityRepresentation` : every continuous unitary
  representation on the complex numbers, on which the null rotations act trivially, is the
  helicity representation for exactly one integer.
- `Lorentz.Vector.exists_eq_helicityRepresentation_iff` : the helicity representations are
  exactly these representations.

- `Lorentz.Vector.existsUnique_eq_helicityRepresentation_of_continuous` : continuity suffices
  for the scalar classification.
- `Lorentz.Vector.nonempty_helicityRepresentation_equiv_iff` : different helicities are
  inequivalent as little-group representations.
- `Lorentz.Vector.existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible` :
  classification up to equivalence in finite dimensions for continuous irreducible complex
  representations with trivial null rotations.
- `Lorentz.Vector.exists_nonempty_equiv_helicityRepresentation_iff` : these conditions are also
  necessary.
- `existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible_of_norm_apply_eq`
  (in `Lorentz.Vector`) : every continuous irreducible finite-dimensional unitary representation
  describes exactly one helicity.
- `exists_ne_zero_forall_representation_apply_eq_helicityRepresentation_smul` (in
  `Lorentz.Vector`) : every nonzero continuous finite-dimensional unitary representation contains
  a state of definite helicity.
- `exists_orthonormalBasis_forall_representation_apply_eq_helicityRepresentation_smul` (in
  `Lorentz.Vector`) : every continuous finite-dimensional unitary representation has an
  orthonormal basis of states of definite helicity.
- `Lorentz.Vector.exists_nonempty_equiv_directSum_helicityRepresentation` : such a representation
  is equivalent to a direct sum of helicity representations.
- `finrank_iInf_eigenspace_eq_card_of_forall_apply_eq_helicityRepresentation_smul` (in
  `Lorentz.Vector`) : the number of basis states of a given helicity is the dimension of the
  space of states of that helicity.
- `Lorentz.Vector.card_eq_card_of_forall_apply_eq_helicityRepresentation_smul` : the helicity
  content does not depend on the basis.
- `Lorentz.Vector.inner_eq_zero_of_forall_apply_eq_helicityRepresentation_smul` : in a unitary
  representation, states of different helicity are orthogonal.
- `Lorentz.Vector.isInternal_iInf_eigenspace_helicityRepresentation` : such a representation is
  the orthogonal direct sum of its spaces of states of definite helicity.
- `Lorentz.Vector.helicityRepresentation_comp_parityLittleGroupEquiv` : parity on the little group
  turns the helicity representation for `n` into the one for `-n`.
- `Lorentz.Vector.helicityRepresentation_parityConjugation_mul_apply` : the little-group element
  that parity applied twice gives acts by `(-1) ^ n`.

## iii. Table of contents

- A. The helicity representations
- B. The null rotations and the axial rotations
- C. Continuity, unitarity, irreducibility and distinct helicities
- D. Classification of the one-dimensional representations
- E. Classification up to equivalence
- F. Finite-dimensional unitary representations
- G. Decomposition into states of definite helicity
- H. Parity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity and infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, pp. 197–198, the representations of the two-dimensional Euclidean
  group. The translations of this group are the null rotations of this module. The
  representations on which they act trivially are labelled by a number that is an integer or a
  half integer. Wigner writes this label `s`. It plays the role of the helicity `-n / 2` of the
  helicity representation for the integer `n` in this module, up to the sign convention.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 193. The little group of a null four-momentum is shown to be
  isomorphic to the two-dimensional Euclidean group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, parity on massless one-particle
  states, which reverses the helicity. [ref: weinberg1995_qft1]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The helicity representations

-/

/-- The helicity representation of the lifted little group of a massless particle with nonzero
energy `E` moving along the z axis, with `c` the speed of light. For an integer `n`, a
little-group element acts on the complex numbers by multiplication with the `n`-th power of its
helicity phase. This describes a massless particle of helicity `-n / 2`. -/
noncomputable def helicityRepresentation (c : SpeedOfLight) (hE : E ≠ 0) (n : ℤ) :
    Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp
    (Circle.coeHom.comp ((zpowGroupHom n).comp (helicityPhase c hE)))

/-- A little-group element acts in the helicity representation for `n` by multiplication with the
`n`-th power of its helicity phase. -/
@[simp]
lemma helicityRepresentation_apply (hE : E ≠ 0) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    helicityRepresentation c hE n A v = (helicityPhase c hE A : ℂ) ^ n * v :=
  rfl

/-- The helicity representation for `-2 s`, with the helicity sign `s = ± 1`, is that of a
circularly polarized photon of helicity `s`. A little-group element multiplies by the real part of
the square of its helicity phase, minus `s I` times its imaginary part. Here `I` is the imaginary
unit. -/
lemma helicityRepresentation_neg_two_mul_apply (hE : E ≠ 0) (s : ℤˣ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    helicityRepresentation c hE (-2 * (s : ℤ)) A v =
      (((helicityPhase c hE A : ℂ) ^ 2).re -
        (s : ℤ) * Complex.I * ((helicityPhase c hE A : ℂ) ^ 2).im) * v := by
  rw [helicityRepresentation_apply]
  congr 1
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [Units.val_one, mul_one, zpow_neg, zpow_ofNat, ← Circle.coe_pow, ← Circle.coe_inv,
      Circle.coe_inv_eq_conj, Circle.coe_pow]
    generalize (helicityPhase c hE A : ℂ) ^ 2 = u
    apply Complex.ext <;> simp
  · rw [Units.val_neg, Units.val_one, mul_neg_one, neg_neg, zpow_ofNat]
    generalize (helicityPhase c hE A : ℂ) ^ 2 = u
    apply Complex.ext <;> simp

/-- The helicity representation for `-2 s`, with the helicity sign `s = ± 1`, acts on a
circularly polarized photon by turning its two linear polarizations. Here `x` and `y` are the same
component of the two linear polarizations, and `I` is the imaginary unit. Let `w` be the helicity
phase of the little-group element `A`. The representation of `A` applied to the amplitude `v`,
times `x + s I y`, is `v` times `x' + s I y'`. Here `x'` is `(w ^ 2).re * x + (w ^ 2).im * y`, and
`y'` is `-(w ^ 2).im * x + (w ^ 2).re * y`. They are the same component of the two polarizations
after turning both by the angle of `w ^ 2` in their plane. -/
lemma helicityRepresentation_neg_two_mul_apply_mul_add (hE : E ≠ 0) (s : ℤˣ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) (x y : ℝ) :
    helicityRepresentation c hE (-2 * (s : ℤ)) A v * ((x : ℂ) + (s : ℤ) * Complex.I * (y : ℂ)) =
      v * ((((helicityPhase c hE A : ℂ) ^ 2).re * x + ((helicityPhase c hE A : ℂ) ^ 2).im * y :
        ℝ) + (s : ℤ) * Complex.I * ((-((helicityPhase c hE A : ℂ) ^ 2).im * x +
          ((helicityPhase c hE A : ℂ) ^ 2).re * y : ℝ) : ℂ)) := by
  rw [helicityRepresentation_neg_two_mul_apply]
  have hs : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self s
  push_cast
  linear_combination (v * (((helicityPhase c hE A : ℂ) ^ 2).im : ℂ) * (y : ℂ)) *
    (-(((s : ℤ) : ℂ) * ((s : ℤ) : ℂ)) * Complex.I_mul_I + hs)

/-- The helicity representation for `n = 0` is the trivial representation, a massless particle of
helicity zero. -/
lemma helicityRepresentation_zero (hE : E ≠ 0) :
    helicityRepresentation c hE 0 = Representation.trivial ℂ _ ℂ := by
  ext A
  simp [Representation.trivial_apply]

/-!

## B. The null rotations and the axial rotations

-/

/-- The null rotations act trivially in every helicity representation. These representations are
those of the massless particles of definite helicity, not of the continuous-spin particles. -/
@[simp]
lemma helicityRepresentation_nullRotation (hE : E ≠ 0) (n : ℤ) (z : ℂ) :
    helicityRepresentation c hE n (nullRotation c hE z) = 1 := by
  ext
  simp

/-- The axial rotation of the phase `w` acts in the helicity representation for `n` by
multiplication with `w ^ n`. -/
lemma helicityRepresentation_axialRotation (hE : E ≠ 0) (n : ℤ) (w : Circle) (v : ℂ) :
    helicityRepresentation c hE n (axialRotation c hE w) v = (w : ℂ) ^ n * v := by
  simp

/-- A little-group element `x` of the semidirect product acts in the helicity representation for
`n` by multiplication with `x.right ^ n`. The null-rotation part `x.left` plays no role. -/
lemma helicityRepresentation_masslessLittleGroupEquiv (hE : E ≠ 0) (n : ℤ)
    (x : Multiplicative ℂ ⋊[axialRotationAction] Circle) (v : ℂ) :
    helicityRepresentation c hE n (masslessLittleGroupEquiv c hE x) v =
      (x.right : ℂ) ^ n * v := by
  rw [helicityRepresentation_apply, helicityPhase_masslessLittleGroupEquiv]

/-- The lifted rotation by the angle `θ` about the direction of motion, the axial rotation of the
phase `exp(i θ / 2)`, acts in the helicity representation for `n` by the phase
`exp(i n θ / 2)`. A state of helicity `λ` picks up `exp(-i λ θ)`, so the particle has helicity
`-n / 2`, the angular momentum along its direction of motion in units of the reduced Planck
constant. -/
lemma helicityRepresentation_axialRotation_circleExp (hE : E ≠ 0) (n : ℤ) (θ : ℝ) (v : ℂ) :
    helicityRepresentation c hE n (axialRotation c hE (Circle.exp (θ / 2))) v =
      Complex.exp ((n / 2 * θ : ℝ) * Complex.I) * v := by
  rw [helicityRepresentation_axialRotation, ← Circle.coe_zpow, ← Circle.exp_intCast_mul,
    Circle.coe_exp]
  congr 3
  push_cast
  ring

/-- The lifted rotation by `2 π` about the direction of motion, the matrix `-1`
(`Lorentz.Vector.axialRotation_neg_one`), acts in the helicity representation for `n` by
`(-1) ^ n`. For odd `n`, a half-integer helicity, it reverses the sign of the state. Such
representations need the double cover `SL(2, ℂ)` of the Lorentz group. -/
lemma helicityRepresentation_axialRotation_neg_one (hE : E ≠ 0) (n : ℤ) (v : ℂ) :
    helicityRepresentation c hE n (axialRotation c hE (-1)) v = (-1) ^ n * v := by
  rw [helicityRepresentation_axialRotation, Circle.coe_neg, Circle.coe_one]

/-!

## C. Continuity, unitarity, irreducibility and distinct helicities

-/

/-- The transformed amplitude varies continuously with both the little-group element and the
initial amplitude. This lets the helicity representation act on measurable wave functions. -/
lemma continuous_helicityRepresentation_apply (hE : E ≠ 0) (n : ℤ) :
    Continuous fun x : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup × ℂ =>
      helicityRepresentation c hE n x.1 x.2 := by
  simp only [helicityRepresentation_apply]
  refine Continuous.mul (Continuous.zpow₀ ?_ n (fun _ => .inl (Circle.coe_ne_zero _)))
    continuous_snd
  simp only [helicityPhase_apply]
  fun_prop

/-- The helicity representations are unitary: they keep the modulus of the state. -/
lemma norm_helicityRepresentation_apply (hE : E ≠ 0) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    ‖helicityRepresentation c hE n A v‖ = ‖v‖ := by
  rw [helicityRepresentation_apply, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]

/-- Different integers give different helicity representations. So the helicity `-n / 2` is
determined by the representation. -/
lemma helicityRepresentation_injective (hE : E ≠ 0) :
    Function.Injective (helicityRepresentation c hE) := by
  intro n m h
  by_contra hnm
  have hk : ((n - m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hnm)
  set w := Circle.exp (Real.pi / (n - m : ℤ))
  have h1 := congrArg (fun D => D (axialRotation c hE w) 1) h
  simp only [helicityRepresentation_axialRotation, mul_one] at h1
  have h2 : w ^ (n - m) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]
    exact Circle.ext (by rw [Circle.coe_zpow, Circle.coe_zpow, h1])
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hk] at h2
  exact Circle.exp_pi_ne_one h2

/-- The little-group action on a nonzero amplitude determines its helicity label. -/
lemma eq_of_forall_helicityRepresentation_apply_eq (hE : E ≠ 0) {n m : ℤ} {a : ℂ}
    (ha : a ≠ 0) (h : ∀ A, helicityRepresentation c hE n A a =
      helicityRepresentation c hE m A a) : n = m := by
  apply helicityRepresentation_injective (c := c) hE
  ext A
  have hA := h A
  simp only [helicityRepresentation_apply] at hA ⊢
  rw [mul_right_cancel₀ ha hA]

/-- The helicity representations are irreducible: the only subspaces of the one-dimensional
state space are zero and everything. -/
lemma isIrreducible_helicityRepresentation (hE : E ≠ 0) (n : ℤ) :
    (helicityRepresentation c hE n).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := by
    rcases IsSimpleOrder.eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-!

## D. Classification of the one-dimensional representations

-/

/-- Wigner's classification of the massless particles of definite helicity. Take a continuous,
unitary representation of the lifted little group on the complex numbers, on which the null
rotations act trivially. It is the helicity representation for exactly one integer `n`. Such a
particle has helicity `-n / 2`. This is Wigner, 1939, section 7, and Bekaert and Boulanger,
section 3.3. -/
lemma existsUnique_eq_helicityRepresentation (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (hD : Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A 1)
    (hD' : ∀ A v, ‖D A v‖ = ‖v‖) (hnull : ∀ z : ℂ, D (nullRotation c hE z) = 1) :
    ∃! n : ℤ, D = helicityRepresentation c hE n := by
  have hlin (A) (v : ℂ) : D A v = D A 1 * v := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  let f : Circle → Circle := fun w =>
    { val := D (axialRotation c hE w) 1
      property := mem_sphere_zero_iff_norm.2 (by rw [hD', norm_one]) }
  have hf (w : Circle) : (f w : ℂ) = D (axialRotation c hE w) 1 := rfl
  let χ : Circle →* Circle :=
    { toFun := f
      map_one' := Circle.ext (by
        rw [hf, (axialRotation c hE).map_one, D.map_one, one_apply_eq_self]
        exact Circle.coe_one.symm)
      map_mul' w₁ w₂ := Circle.ext (by
        rw [Circle.coe_mul, hf, hf, hf, map_mul, map_mul, mul_apply_eq_comp, hlin _ (D _ 1),
          mul_comm]) }
  obtain ⟨n, hn⟩ := Circle.exists_eq_zpow_of_continuous χ
    (continuous_induced_rng.2 (hD.comp (continuous_axialRotation hE)))
  refine ⟨n, ?_, fun m hm => helicityRepresentation_injective hE (hm.symm.trans ?_)⟩
  all_goals
    ext A
    rw [representation_apply_eq_representation_axialRotation_helicityPhase hE D hnull A,
      helicityRepresentation_apply, mul_one, ← Circle.coe_zpow, ← hn]
    exact (hf _).symm

/-- The helicity representations are exactly the continuous, unitary representations of the
lifted little group on the complex numbers on which the null rotations act trivially. -/
lemma exists_eq_helicityRepresentation_iff (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ) :
    (∃ n : ℤ, D = helicityRepresentation c hE n) ↔
      (Continuous fun A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A 1) ∧
      (∀ A v, ‖D A v‖ = ‖v‖) ∧ ∀ z : ℂ, D (nullRotation c hE z) = 1 := by
  refine ⟨?_, fun ⟨hD, hD', hnull⟩ =>
    (existsUnique_eq_helicityRepresentation hE D hD hD' hnull).exists⟩
  rintro ⟨n, rfl⟩
  exact ⟨(continuous_helicityRepresentation_apply hE n).comp (.prodMk continuous_id
    continuous_const), norm_helicityRepresentation_apply hE n,
    helicityRepresentation_nullRotation hE n⟩

/-!

## E. Classification up to equivalence

-/

/-- Every continuous scalar action of the lifted massless little group has a unique helicity. -/
lemma existsUnique_eq_helicityRepresentation_of_continuous (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (hD : Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A 1) :
    ∃! n : ℤ, D = helicityRepresentation c hE n :=
  existsUnique_eq_helicityRepresentation hE D hD
    (norm_representation_apply_of_continuous_axialRotation hE D
      (hD.comp (continuous_axialRotation hE))) (representation_nullRotation_eq_one hE D)

/-- Distinct helicities give inequivalent representations of the lifted massless little group. -/
lemma nonempty_helicityRepresentation_equiv_iff (hE : E ≠ 0) (n m : ℤ) :
    Nonempty ((helicityRepresentation c hE n).Equiv (helicityRepresentation c hE m)) ↔
      n = m := by
  constructor
  · rintro ⟨e⟩
    refine eq_of_forall_helicityRepresentation_apply_eq (c := c) hE one_ne_zero fun A => ?_
    have h := e.eq_of_forall_apply_eq_smul (g := A)
      (a := (helicityPhase c hE A : ℂ) ^ n) (b := (helicityPhase c hE A : ℂ) ^ m)
      (helicityRepresentation_apply hE n A) (helicityRepresentation_apply hE m A)
    rw [helicityRepresentation_apply, helicityRepresentation_apply, h]
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩

/-- Each continuous irreducible finite-dimensional complex representation of the lifted
massless little group with trivial null
rotations describes exactly one helicity. -/
lemma existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hirr : D.IsIrreducible) (hnull : ∀ z : ℂ, D (nullRotation c hE z) = 1)
    (hD : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v) :
    ∃! n : ℤ, Nonempty (D.Equiv (helicityRepresentation c hE n)) := by
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_eq_one_of_isIrreducible_of_forall_nullRotation_eq_one hE D hirr hnull,
      Module.finrank_self])
  let D' : Representation ℂ _ ℂ := (e.conjAlgEquiv ℂ).toMonoidHom.comp D
  have he : D.Equiv D' := Representation.Equiv.mk e fun A => by
    refine LinearMap.ext fun v => ?_
    exact (congrArg (fun x => e (D A x)) (e.symm_apply_apply v)).symm
  obtain ⟨n, hn, -⟩ := existsUnique_eq_helicityRepresentation_of_continuous hE D'
    (e.toLinearMap.continuous_of_finiteDimensional.comp (hD (e.symm 1)))
  rw [hn] at he
  refine ⟨n, ⟨he⟩, ?_⟩
  rintro m ⟨f⟩
  exact (nonempty_helicityRepresentation_equiv_iff hE m n).1 ⟨f.symm.trans he⟩

/-- In any equivalent realization of a helicity representation the little group acts by the
same phases. -/
lemma representation_apply_of_equiv_helicityRepresentation {V : Type*}
    [AddCommGroup V] [Module ℂ V] (hE : E ≠ 0) {n : ℤ}
    {D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V}
    (e : D.Equiv (helicityRepresentation c hE n))
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : V) :
    D A v = (helicityPhase c hE A : ℂ) ^ n • v := by
  apply EquivLike.injective e
  rw [map_smul]
  exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap A v

/-- The finite-dimensional helicity representations are exactly the continuous irreducible
complex representations of the lifted massless little group with trivial null rotations. -/
lemma exists_nonempty_equiv_helicityRepresentation_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V) :
    (∃ n : ℤ, Nonempty (D.Equiv (helicityRepresentation c hE n))) ↔
      D.IsIrreducible ∧ (∀ z : ℂ, D (nullRotation c hE z) = 1) ∧
        ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
          (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v := by
  refine ⟨?_, fun ⟨hirr, hnull, hD⟩ =>
    (existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible hE D hirr hnull hD).exists⟩
  rintro ⟨n, ⟨e⟩⟩
  refine ⟨e.isIrreducible_iff.2 (isIrreducible_helicityRepresentation hE n), ?_, ?_⟩
  · intro z
    refine LinearMap.ext fun v => ?_
    rw [representation_apply_of_equiv_helicityRepresentation hE e, helicityPhase_nullRotation,
      Circle.coe_one, one_zpow, one_smul, one_apply_eq_self]
  · intro v
    simp only [representation_apply_of_equiv_helicityRepresentation hE e]
    refine Continuous.smul (Continuous.zpow₀ ?_ n (fun _ => .inl (Circle.coe_ne_zero _)))
      continuous_const
    simp only [helicityPhase_apply]
    fun_prop

/-!

## F. Finite-dimensional unitary representations

-/

/-- Each continuous irreducible finite-dimensional unitary representation of the lifted massless
little group describes exactly one helicity. -/
lemma existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible_of_norm_apply_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hirr : D.IsIrreducible) (hD : ∀ A v, ‖D A v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v) :
    ∃! n : ℤ, Nonempty (D.Equiv (helicityRepresentation c hE n)) :=
  existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible hE D hirr
    (representation_nullRotation_eq_one_of_norm_apply_eq hE D hD) hc

/-- In a continuous finite-dimensional unitary representation of the lifted massless little
group, a nonzero state turned into a multiple of itself by every axial rotation has definite
helicity. -/
lemma exists_forall_representation_apply_eq_helicityRepresentation_smul_of_axialRotation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v)
    {x : V} (hx : x ≠ 0) (h : ∀ w : Circle, ∃ a : ℂ, D (axialRotation c hE w) x = a • x) :
    ∃ n : ℤ, ∀ A, D A x = helicityRepresentation c hE n A 1 • x := by
  obtain ⟨f, hf⟩ := Representation.exists_monoidHom_circle_forall_apply_eq_smul
    (D.comp (axialRotation c hE)) (fun _ => hD _) hx h
  have hf' (w : Circle) : D (axialRotation c hE w) x = (f w : ℂ) • x := hf w
  have hcont : Continuous fun w => (f w : ℂ) := by
    refine (isClosedEmbedding_smul_left hx).isInducing.continuous_iff.2 ?_
    have h := (hc x).comp (continuous_axialRotation hE)
    simp only [Function.comp_def, hf'] at h
    exact h
  obtain ⟨n, hn⟩ := Circle.exists_eq_zpow_of_continuous f (hcont.subtype_mk _)
  refine ⟨n, fun A => ?_⟩
  rw [representation_apply_eq_representation_axialRotation_helicityPhase hE D
    (representation_nullRotation_eq_one_of_norm_apply_eq hE D hD) A]
  rw [helicityRepresentation_apply, mul_one, ← Circle.coe_zpow, ← hn]
  exact hf' _

/-- Every nonzero continuous finite-dimensional unitary representation of the lifted massless
little group contains a state of definite helicity. -/
lemma exists_ne_zero_forall_representation_apply_eq_helicityRepresentation_smul {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v) :
    ∃ x : V, x ≠ 0 ∧ ∃ n : ℤ, ∀ A, D A x = helicityRepresentation c hE n A 1 • x := by
  obtain ⟨x, -, hx, h⟩ := Module.End.exists_mem_ne_zero_forall_exists_apply_eq_smul_of_commute
    (fun w : Circle => D (axialRotation c hE w))
    (fun w w' => ((Commute.all w w').map (axialRotation c hE)).map D) ⊤
    (fun _ _ _ => Submodule.mem_top) top_ne_bot
  exact ⟨x, hx,
    exists_forall_representation_apply_eq_helicityRepresentation_smul_of_axialRotation hE D hD hc
      hx h⟩

/-!

## G. Decomposition into states of definite helicity

-/

/-- Every continuous finite-dimensional unitary representation of the lifted massless little
group has an orthonormal basis of states of definite helicity. -/
lemma exists_orthonormalBasis_forall_representation_apply_eq_helicityRepresentation_smul
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V) (n : Fin (Module.finrank ℂ V) → ℤ),
      ∀ i A, D A (b i) = helicityRepresentation c hE (n i) A 1 • b i := by
  obtain ⟨b, hb⟩ := Representation.exists_orthonormalBasis_forall_exists_apply_eq_smul
    (D.comp (axialRotation c hE)) (fun _ => hD _)
  choose n hn using fun i =>
    exists_forall_representation_apply_eq_helicityRepresentation_smul_of_axialRotation hE D hD hc
      (b.orthonormal.ne_zero i) (hb i)
  exact ⟨b, n, hn⟩

/-- In an orthonormal basis of states of definite helicity, an element of the lifted massless
little group acts on each coordinate by the helicity representation of that basis state. -/
lemma repr_representation_apply_of_forall_apply_eq_helicityRepresentation_smul {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι] (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (b : OrthonormalBasis ι ℂ V) (n : ι → ℤ)
    (hn : ∀ i A, D A (b i) = helicityRepresentation c hE (n i) A 1 • b i)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : V) (i : ι) :
    b.repr (D A v) i = helicityRepresentation c hE (n i) A (b.repr v i) := by
  classical
  have h := b.toBasis.ext (f₁ := (b.toBasis.coord i).comp (D A))
    (f₂ := helicityRepresentation c hE (n i) A ∘ₗ b.toBasis.coord i) fun j => by
      simp only [LinearMap.coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis, hn,
        map_smul, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.1 b.orthonormal i j, smul_eq_mul,
        helicityRepresentation_apply, mul_one]
      split_ifs with hij
      · subst hij
        rfl
      · simp
  simpa only [LinearMap.coe_comp, Function.comp_apply, Module.Basis.coord_apply,
    OrthonormalBasis.coe_toBasis_repr_apply] using LinearMap.congr_fun h v

/-- A continuous finite-dimensional unitary representation of the lifted massless little group is
equivalent to a direct sum of helicity representations. -/
lemma exists_nonempty_equiv_directSum_helicityRepresentation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v) :
    ∃ n : Fin (Module.finrank ℂ V) → ℤ,
      Nonempty (D.Equiv (Representation.directSum fun i => helicityRepresentation c hE (n i))) := by
  obtain ⟨b, n, hn⟩ :=
    exists_orthonormalBasis_forall_representation_apply_eq_helicityRepresentation_smul hE D hD hc
  let e : V ≃ₗ[ℂ] DirectSum (Fin (Module.finrank ℂ V)) fun _ => ℂ :=
    b.toBasis.equivFun.trans (DirectSum.linearEquivFunOnFintype ℂ _ fun _ => ℂ).symm
  refine ⟨n, ⟨Representation.Equiv.mk e fun A => LinearMap.ext fun v => ?_⟩⟩
  refine (DirectSum.linearEquivFunOnFintype ℂ _ fun _ => ℂ).injective (funext fun i => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, e,
    LinearEquiv.trans_apply, Representation.directSum_apply,
    DirectSum.linearEquivFunOnFintype_apply, DirectSum.lmap_apply,
    OrthonormalBasis.coe_toBasis_repr]
  exact repr_representation_apply_of_forall_apply_eq_helicityRepresentation_smul hE D b n hn A v i

/-- For an orthonormal basis of states of definite helicity in a representation of the lifted
massless little group, the number of basis states of a given helicity is the dimension of the
space of states of that helicity. -/
lemma finrank_iInf_eigenspace_eq_card_of_forall_apply_eq_helicityRepresentation_smul
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι] (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (b : OrthonormalBasis ι ℂ V) (n : ι → ℤ)
    (hn : ∀ i A, D A (b i) = helicityRepresentation c hE (n i) A 1 • b i) (k : ℤ) :
    Module.finrank ℂ (⨅ A, Module.End.eigenspace (D A) (helicityRepresentation c hE k A 1) :
      Submodule ℂ V) = Fintype.card {i // n i = k} := by
  classical
  have hspan : (⨅ A, Module.End.eigenspace (D A) (helicityRepresentation c hE k A 1) :
      Submodule ℂ V) =
      Submodule.span ℂ (Set.range fun i : {i // n i = k} => b i) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : b.repr v i = 0
      · rw [hi, zero_smul]
        exact Submodule.zero_mem _
      · have hik : n i = k := by
          refine eq_of_forall_helicityRepresentation_apply_eq (c := c) hE hi fun A => ?_
          have hA := Module.End.mem_eigenspace_iff.1 (Submodule.mem_iInf _ |>.1 hv A)
          rw [← repr_representation_apply_of_forall_apply_eq_helicityRepresentation_smul hE D b n
            hn A v i, hA, map_smul, PiLp.smul_apply, smul_eq_mul, helicityRepresentation_apply,
            helicityRepresentation_apply, mul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩)
    · rintro _ ⟨⟨i, rfl⟩, rfl⟩
      refine Submodule.mem_iInf _ |>.2 fun A => Module.End.mem_eigenspace_iff.2 ?_
      exact hn i A
  rw [hspan, finrank_span_eq_card]
  exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective

/-- Two orthonormal bases of states of definite helicity in a representation of the lifted
massless little group contain the same number of states of each helicity. -/
lemma card_eq_card_of_forall_apply_eq_helicityRepresentation_smul
    {V ι ι' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι] [Fintype ι']
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (b : OrthonormalBasis ι ℂ V) (n : ι → ℤ)
    (hn : ∀ i A, D A (b i) = helicityRepresentation c hE (n i) A 1 • b i)
    (b' : OrthonormalBasis ι' ℂ V) (n' : ι' → ℤ)
    (hn' : ∀ i A, D A (b' i) = helicityRepresentation c hE (n' i) A 1 • b' i) (k : ℤ) :
    Fintype.card {i // n i = k} = Fintype.card {i // n' i = k} := by
  rw [← finrank_iInf_eigenspace_eq_card_of_forall_apply_eq_helicityRepresentation_smul hE D b n
    hn, finrank_iInf_eigenspace_eq_card_of_forall_apply_eq_helicityRepresentation_smul hE D b' n'
    hn']

/-- In a unitary representation of the lifted massless little group, states of different helicity
are orthogonal. -/
lemma inner_eq_zero_of_forall_apply_eq_helicityRepresentation_smul {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖) {k l : ℤ} (hkl : k ≠ l) {v w : V}
    (hv : ∀ A, D A v = helicityRepresentation c hE k A 1 • v)
    (hw : ∀ A, D A w = helicityRepresentation c hE l A 1 • w) :
    inner ℂ v w = 0 := by
  by_cases hv0 : v = 0
  · rw [hv0, inner_zero_left]
  obtain ⟨A, hA⟩ : ∃ A, helicityRepresentation c hE k A 1 ≠ helicityRepresentation c hE l A 1 := by
    by_contra h
    push Not at h
    exact hkl (eq_of_forall_helicityRepresentation_apply_eq (c := c) hE one_ne_zero h)
  exact LinearIsometry.inner_eq_zero_of_apply_eq_smul_of_ne ⟨D A, hD A⟩ (hv A) (hw A) hv0 hA

/-- Every continuous finite-dimensional unitary representation of the lifted massless little group
is the orthogonal direct sum of its spaces of states of definite helicity. -/
lemma isInternal_iInf_eigenspace_helicityRepresentation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hE : E ≠ 0)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ A v, ‖D A v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup => D A v) :
    DirectSum.IsInternal fun k : ℤ =>
      (⨅ A, Module.End.eigenspace (D A) (helicityRepresentation c hE k A 1) : Submodule ℂ V) := by
  have hO : OrthogonalFamily ℂ (fun k : ℤ =>
      (⨅ A, Module.End.eigenspace (D A) (helicityRepresentation c hE k A 1) : Submodule ℂ V))
      fun k => (⨅ A, Module.End.eigenspace (D A) (helicityRepresentation c hE k A 1) :
        Submodule ℂ V).subtypeₗᵢ := by
    refine orthogonalFamily_iff_pairwise.2 fun k l hkl => ?_
    refine Submodule.isOrtho_iff_inner_eq.2 fun v hv w hw => ?_
    exact inner_eq_zero_of_forall_apply_eq_helicityRepresentation_smul hE D hD hkl
      (fun A => Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv A))
      (fun A => Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw A))
  obtain ⟨b, n, hn⟩ :=
    exists_orthonormalBasis_forall_representation_apply_eq_helicityRepresentation_smul hE D hD hc
  have htop : (⨆ k : ℤ, (⨅ A, Module.End.eigenspace (D A)
      (helicityRepresentation c hE k A 1) : Submodule ℂ V)) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← b.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem (n i) ((Submodule.mem_iInf _).2 fun A => ?_)
    exact Module.End.mem_eigenspace_iff.2 (hn i A)
  rw [hO.isInternal_iff, htop, Submodule.top_orthogonal_eq_bot]

/-!

## H. Parity

-/

/-- Parity on the lifted little group of a massless particle moving along the z axis turns the
helicity representation for the integer `n` into the one for `-n`. -/
lemma helicityRepresentation_comp_parityLittleGroupEquiv (hE : E ≠ 0) (n : ℤ) {J : SL(2, ℂ)}
    (hJ : toLorentzGroup J • masslessMomentum c E (2 : Fin 3) =
      (parity : LorentzGroup 3) • masslessMomentum c E (2 : Fin 3)) :
    (helicityRepresentation c hE n).comp (parityLittleGroupEquiv J hJ).toMonoidHom =
      helicityRepresentation c hE (-n) := by
  refine MonoidHom.ext fun X => LinearMap.ext fun v => ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, helicityRepresentation_apply,
    helicityRepresentation_apply, helicityPhase_parityLittleGroupEquiv, Circle.coe_inv,
    _root_.inv_zpow']

/-- For a massless particle moving along the z axis, the little-group element that parity applied
twice gives acts in the helicity representation for the integer `n` by the sign `(-1) ^ n`. -/
lemma helicityRepresentation_parityConjugation_mul_apply (hE : E ≠ 0) (n : ℤ) {J : SL(2, ℂ)}
    (hJ : toLorentzGroup J • masslessMomentum c E (2 : Fin 3) =
      (parity : LorentzGroup 3) • masslessMomentum c E (2 : Fin 3)) (v : ℂ) :
    helicityRepresentation c hE n
        ⟨parityConjugation J * J, parityConjugation_mul_mem_comap_stabilizer hJ⟩ v =
      (-1) ^ n * v := by
  rw [helicityRepresentation_apply, helicityPhase_parityConjugation_mul hE hJ, Circle.coe_neg,
    Circle.coe_one]

end Vector

end Lorentz
