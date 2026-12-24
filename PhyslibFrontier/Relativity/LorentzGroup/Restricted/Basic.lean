/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
public import Physlib.Units.WithDim.Basic
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
/-!

# Invariants of the restricted Lorentz group

## i. Overview

Physlib's `LorentzGroup.restricted d` is the group of proper orthochronous Lorentz
transformations. They are the Lorentz transformations that can be built up continuously from the
identity. They keep the direction of time and the handedness of space.

In this module we find what such a transformation keeps of a Lorentz vector, such as a
four-momentum. Like every Lorentz transformation, it keeps the Minkowski square `⟪p, p⟫ₘ`. Being
orthochronous, it also keeps the sign of the time component of a vector that is not spacelike. For
a four-momentum this is the sign of the energy. A spacelike four-momentum can be boosted to an
energy of either sign, so there is no such invariant for it. For an orbit of positive energy,
the invariant has a consequence. No four-momentum of the orbit is minus another one, or minus
itself.

These are the invariants of the momentum orbits in Wigner's classification of the particles. The
file `LorentzGroup/Restricted/Orbit.lean` shows that, in `3 + 1` dimensions, they fix the orbit.
To change variables in integrals over such an orbit, we show that each restricted Lorentz
transformation acts measurably on it. We use this when proving invariance of the measure on
the positive-energy mass shell of a massive or massless particle. The Euclidean norm of the
four-momenta is measurable on the orbit too, so that fall-off conditions at large momenta make
sense.

The little group of a standard momentum consists of the transformations that fix it. When the
momentum is a nonzero multiple of a basis vector, we need only compare the corresponding column
of the Lorentz matrix with the same column of the identity matrix.

## ii. Key results

- `Lorentz.Vector.minkowskiProduct_self_eq_of_mem_orbit` : all vectors of an orbit have the same
  Minkowski square.
- `Lorentz.Vector.sign_timeComponent_eq_of_mem_orbit` : all vectors of the orbit of a vector that
  is not spacelike have time components of the same sign.
- `Lorentz.Vector.timeComponent_pos_of_mem_orbit` : in particular, the orbit of a
  positive-energy four-momentum that is not spacelike has positive energy throughout.
- `Lorentz.Vector.ne_neg_of_mem_orbit` : so no four-momentum of such an orbit is minus another
  one, or minus itself.
- `Lorentz.Vector.mem_stabilizer_basis_iff` : a restricted Lorentz transformation fixes a basis
  vector exactly when the corresponding column of its matrix equals that of the identity matrix.

## iii. Table of contents

- A. The orbit action and the Minkowski square
- B. The sign of the time component
- C. Stabilizers of basis vectors

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open LorentzGroup

variable {d : ℕ}

/-!

## A. The orbit action and the Minkowski square

-/

/-- Each restricted Lorentz transformation acts measurably on the orbit of any momentum.
This lets us change variables by a Lorentz transformation when integrating over the orbit. -/
lemma measurable_smul_orbit (q : Vector d) (Λ : restricted d) :
    Measurable (fun k : MulAction.orbit (restricted d) q => Λ • k) := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  exact (actionCLM Λ.val).continuous.comp continuous_subtypeVal

/-- The restricted Lorentz group acts measurably on the orbit of any momentum. With a
Lorentz-invariant measure on the orbit, each transformation then preserves the measure. -/
instance (q : Vector d) :
    MeasurableConstSMul (restricted d) (MulAction.orbit (restricted d) q) :=
  ⟨measurable_smul_orbit q⟩

/-- The Euclidean norm `‖k‖` of the four-momentum `k` is an almost everywhere strongly measurable
function on the orbit, for every measure `ν` on it. Fall-off conditions on wave functions at large
momenta, such as the integrability of `‖k‖` times their modulus, use this. -/
lemma aestronglyMeasurable_norm_orbit {q : Vector d}
    (ν : MeasureTheory.Measure (MulAction.orbit (restricted d) q)) :
    MeasureTheory.AEStronglyMeasurable
      (fun k : MulAction.orbit (restricted d) q => ‖(k : Vector d)‖) ν :=
  (continuous_norm.comp continuous_subtypeVal).aestronglyMeasurable

/-- A restricted Lorentz transformation keeps the Minkowski square of a vector, so all vectors of
an orbit have the same Minkowski square. For a four-momentum this is the square of the product of
its mass and the speed of light, so the mass is the same along the orbit. -/
lemma minkowskiProduct_self_eq_of_mem_orbit {p q : Vector d}
    (h : q ∈ MulAction.orbit (restricted d) p) : ⟪q, q⟫ₘ = ⟪p, p⟫ₘ := by
  obtain ⟨Λ, rfl⟩ := MulAction.mem_orbit_iff.mp h
  rw [Subgroup.smul_def, minkowskiProduct_invariant]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The invariance of the Minkowski square of a four-momentum holds in every system of units. -/
lemma minkowskiProduct_self_eq_of_mem_orbit_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (p q : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      q.val ∈ MulAction.orbit (restricted d) p.val → ⟪q.val, q.val⟫ₘ = ⟪p.val, p.val⟫ₘ) := by
  intro u v
  funext p q
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true minkowskiProduct_self_eq_of_mem_orbit
    minkowskiProduct_self_eq_of_mem_orbit)

/-!

## B. The sign of the time component

-/

/-- A restricted Lorentz transformation keeps the sign of the time component of a vector that is
not spacelike: it maps the future light cone and its interior to themselves, and likewise the past
ones. For four-momenta, this is the sign of the energy. -/
lemma sign_timeComponent_eq_of_mem_orbit {p q : Vector d} (hp : 0 ≤ ⟪p, p⟫ₘ)
    (h : q ∈ MulAction.orbit (restricted d) p) :
    SignType.sign q.timeComponent = SignType.sign p.timeComponent := by
  obtain ⟨Λ, rfl⟩ := MulAction.mem_orbit_iff.mp h
  have hΛ := isOrthochronous_of_restricted Λ
  have hsq : ⟪Λ.1 • p, Λ.1 • p⟫ₘ = ⟪p, p⟫ₘ := minkowskiProduct_invariant p p Λ.1
  have hnn : 0 ≤ (Λ.1 • p).timeComponent ↔ 0 ≤ p.timeComponent := by
    have h := causallyFollows_lorentzGroup_smul_iff hΛ (p := 0) (q := p)
    rwa [smul_zero, causallyFollows_zero_iff, causallyFollows_zero_iff, hsq, and_iff_right hp,
      and_iff_right hp] at h
  have hnp : (Λ.1 • p).timeComponent ≤ 0 ↔ p.timeComponent ≤ 0 := by
    have h := causallyFollows_lorentzGroup_smul_iff hΛ (p := 0) (q := -p)
    rwa [smul_zero, causallyFollows_zero_iff, causallyFollows_zero_iff, smul_neg,
      minkowskiProduct_neg_neg, minkowskiProduct_neg_neg, hsq, and_iff_right hp, and_iff_right hp,
      ← neg_one_smul ℝ (Λ.1 • p), ← neg_one_smul ℝ p, timeComponent_smul, timeComponent_smul,
      neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg] at h
  rw [Subgroup.smul_def]
  rcases lt_trichotomy p.timeComponent 0 with h | h | h
  · rw [sign_neg h, sign_neg (lt_of_not_ge fun h' => h.not_ge (hnn.mp h'))]
  · rw [h, sign_zero, sign_eq_zero_iff]
    exact le_antisymm (hnp.mpr h.le) (hnn.mpr h.ge)
  · rw [sign_pos h, sign_pos (lt_of_not_ge fun h' => h.not_ge (hnp.mp h'))]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The invariance of the sign of the energy of a four-momentum that is not spacelike holds in
every system of units. -/
lemma sign_timeComponent_eq_of_mem_orbit_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (p q : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      0 ≤ ⟪p.val, p.val⟫ₘ → q.val ∈ MulAction.orbit (restricted d) p.val →
        SignType.sign q.val.timeComponent = SignType.sign p.val.timeComponent) := by
  intro u v
  funext p q
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true sign_timeComponent_eq_of_mem_orbit
    sign_timeComponent_eq_of_mem_orbit)

/-- Every four-momentum in the orbit of a positive-energy four-momentum that is not spacelike
has positive energy. -/
lemma timeComponent_pos_of_mem_orbit {p q : Vector d} (hp : 0 ≤ ⟪p, p⟫ₘ)
    (ht : 0 < p.timeComponent) (h : q ∈ MulAction.orbit (restricted d) p) :
    0 < q.timeComponent := by
  have hs := sign_timeComponent_eq_of_mem_orbit hp h
  rwa [sign_pos ht, sign_eq_one_iff] at hs

open Dimension UnitDependent LTMCTUnitChoices in
/-- That the orbit of a positive-energy four-momentum that is not spacelike has positive energy
holds in every system of units. -/
lemma timeComponent_pos_of_mem_orbit_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (p q : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      0 ≤ ⟪p.val, p.val⟫ₘ → 0 < p.val.timeComponent →
        q.val ∈ MulAction.orbit (restricted d) p.val → 0 < q.val.timeComponent) := by
  intro u v
  funext p q
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true timeComponent_pos_of_mem_orbit timeComponent_pos_of_mem_orbit)

/-- Take the orbit of a positive-energy four-momentum that is not spacelike. No four-momentum of
the orbit is minus another one, or minus itself. Both have positive energy, so their sum has
positive energy and is not zero. This is used to show that a real field built from plane waves
on such an orbit determines its amplitudes. -/
lemma ne_neg_of_mem_orbit {p q q' : Vector d} (hp : 0 ≤ ⟪p, p⟫ₘ) (ht : 0 < p.timeComponent)
    (hq : q ∈ MulAction.orbit (restricted d) p) (hq' : q' ∈ MulAction.orbit (restricted d) p) :
    q ≠ -q' := fun h => by
  have h₁ := timeComponent_pos_of_mem_orbit hp ht hq
  rw [h, timeComponent_neg] at h₁
  linarith [timeComponent_pos_of_mem_orbit hp ht hq']

open Dimension UnitDependent LTMCTUnitChoices in
/-- Take the orbit of a positive-energy four-momentum that is not spacelike. That no four-momentum
of the orbit is minus another one, or minus itself, holds in every system of units. -/
lemma ne_neg_of_mem_orbit_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (p q q' : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      0 ≤ ⟪p.val, p.val⟫ₘ → 0 < p.val.timeComponent →
        q.val ∈ MulAction.orbit (restricted d) p.val →
          q'.val ∈ MulAction.orbit (restricted d) p.val → q.val ≠ -q'.val) := by
  intro u v
  funext p q q'
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true ne_neg_of_mem_orbit ne_neg_of_mem_orbit)

/-!

## C. Stabilizers of basis vectors

-/

/-- A restricted Lorentz transformation fixes a time or space basis vector exactly when the
corresponding column of its matrix equals that of the identity. This also characterizes the
little group of a momentum equal to that basis vector. -/
lemma mem_stabilizer_basis_iff (ν : Fin 1 ⊕ Fin d) (Λ : restricted d) :
    Λ ∈ MulAction.stabilizer (restricted d) (basis ν) ↔
      ∀ μ, Λ.1.1 μ ν = if ν = μ then 1 else 0 := by
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  constructor
  · intro h μ
    simpa [smul_eq_sum, basis_apply] using congrArg (fun p : Vector d => p μ) h
  · intro h
    ext μ
    simp [smul_eq_sum, basis_apply, h]

end Vector

end Lorentz
