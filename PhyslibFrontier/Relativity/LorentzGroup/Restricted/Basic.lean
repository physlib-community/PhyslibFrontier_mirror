/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
/-!

# Invariants of the restricted Lorentz group

## i. Overview

Physlib's `LorentzGroup.restricted d` is the group of proper orthochronous Lorentz
transformations. They are the Lorentz transformations that can be built up continuously from the
identity. They keep the direction of time and the handedness of space.

In this module we find what such a transformation keeps of a Lorentz vector, such as a
four-momentum. Like every Lorentz transformation, it keeps the Minkowski square `⟪p, p⟫ₘ`. It
also keeps Minkowski products. So on an orbit, the components of the four-momenta along a
four-vector take the same values as along any Lorentz transformation of that four-vector. Being
orthochronous, it also keeps the sign of the time component of a vector that is not spacelike. For
a four-momentum this is the sign of the energy. So it keeps the causal future of the origin. These
are the four-momenta that are not spacelike and have nonnegative energy. A spacelike four-momentum
can be boosted to an energy of either sign, so there is no such invariant for it. For an orbit of
positive energy, the invariant has a consequence. No four-momentum of the orbit is minus another
one, or minus itself. Take an orbit in the causal future of the origin. The reverse
Cauchy–Schwarz inequality bounds the component of each of its four-momenta along a causal future
four-vector from below. This gives the lower bound on the spectrum of the four-momentum operator.

These are the invariants of the momentum orbits in Wigner's classification of the particles. The
file `LorentzGroup/Restricted/Orbit.lean` shows that, in `3 + 1` dimensions, they fix the orbit.
A restricted Lorentz transformation acts continuously on the orbit, jointly in the
transformation and the four-momentum. So each restricted Lorentz transformation acts measurably on
the orbit, which lets us change variables by it in integrals over the orbit. We use this when
proving invariance of the measure on the positive-energy mass shell of a massive or massless
particle. The Euclidean norm of the
four-momenta is measurable on the orbit too, so that fall-off conditions at large momenta make
sense. So is the set of four-momenta whose component along a fixed four-vector is bounded. Wave
functions can be cut off to it. These cut-offs show that the four-momentum operator on the
one-particle space has a dense domain.

The little group of a standard momentum consists of the transformations that fix it. When the
momentum is a nonzero multiple of a basis vector, we need only compare the corresponding column
of the Lorentz matrix with the same column of the identity matrix.

## ii. Key results

- `Lorentz.Vector.minkowskiProduct_self_eq_of_mem_orbit` : all vectors of an orbit have the same
  Minkowski square.
- `Lorentz.Vector.exists_minkowskiProduct_eq_of_mem_orbit` : the components of the four-momenta
  of an orbit along `a` take the same values as along `b` when `a` is a Lorentz transformation of
  `b`.
- `Lorentz.Vector.sign_timeComponent_eq_of_mem_orbit` : all vectors of the orbit of a vector that
  is not spacelike have time components of the same sign.
- `Lorentz.Vector.timeComponent_pos_of_mem_orbit` : in particular, the orbit of a
  positive-energy four-momentum that is not spacelike has positive energy throughout.
- `Lorentz.Vector.causallyFollows_zero_of_mem_orbit` : the orbit of a four-momentum in the causal
  future of the origin stays in it.
- `Lorentz.Vector.sqrt_mul_sqrt_le_minkowskiProduct_of_mem_orbit` : on such an orbit, the
  component of each four-momentum along a causal future four-vector `a` is bounded below.
- `Lorentz.Vector.ne_neg_of_mem_orbit` : so no four-momentum of such an orbit is minus another
  one, or minus itself.
- `Lorentz.Vector.mem_stabilizer_basis_iff` : a restricted Lorentz transformation fixes a basis
  vector exactly when the corresponding column of its matrix equals that of the identity matrix.

## iii. Table of contents

- A. The orbit action, continuity, measurability and the Minkowski square
- B. The sign of the time component
- C. Stabilizers of basis vectors

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, p. 186. The representations are sorted by their four-momenta, which
  are timelike, null, zero or spacelike. The timelike and the null ones are sorted again by the
  sign of the energy.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/186>.
  [ref: wigner_1939]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5,
  Proposition 30 (the reverse Cauchy–Schwarz inequality, stated there for timelike vectors).
  <https://doi.org/10.1016/S0079-8169(08)60040-9>. [ref: oneill1983semi]
* Wikipedia contributors, Minkowski space, section Properties of time-like vectors, subsection
  Norm and reversed Cauchy inequality (the inequality for two timelike vectors in the same light
  cone). <https://en.wikipedia.org/wiki/Minkowski_space#Norm_and_reversed_Cauchy_inequality>.
  [ref: wikipedia_minkowski_space]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open LorentzGroup

variable {d : ℕ}

/-!

## A. The orbit action, continuity, measurability and the Minkowski square

-/

/-- On the orbit of any momentum, the transformed four-momentum depends continuously on the
restricted Lorentz transformation and the four-momentum together. Continuous representations of
the Poincaré group on wave functions over the orbit rely on this. -/
instance (q : Vector d) :
    ContinuousSMul (restricted d) (MulAction.orbit (restricted d) q) where
  continuous_smul := continuous_induced_rng.2
    (continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

/-- Each restricted Lorentz transformation acts measurably on the orbit of any momentum. This lets
us change variables by a Lorentz transformation when integrating over the orbit. -/
instance (q : Vector d) :
    MeasurableConstSMul (restricted d) (MulAction.orbit (restricted d) q) :=
  ⟨fun Λ => (continuous_const_smul Λ).measurable⟩

/-- The Euclidean norm `‖k‖` of the four-momentum `k` is an almost everywhere strongly measurable
function on the orbit, for every measure `ν` on it. Fall-off conditions on wave functions at large
momenta, such as the integrability of `‖k‖` times their modulus, use this. -/
lemma aestronglyMeasurable_norm_orbit {q : Vector d}
    (ν : MeasureTheory.Measure (MulAction.orbit (restricted d) q)) :
    MeasureTheory.AEStronglyMeasurable
      (fun k : MulAction.orbit (restricted d) q => ‖(k : Vector d)‖) ν :=
  (continuous_norm.comp continuous_subtypeVal).aestronglyMeasurable

/-- The four-momenta `k` of an orbit whose component `⟪k, a⟫ₘ` along the four-vector `a` is at
most the real bound `r` in absolute value form a measurable set. -/
lemma measurableSet_abs_minkowskiProduct_le {q : Vector d} (a : Vector d) (r : ℝ) :
    MeasurableSet {k : MulAction.orbit (restricted d) q | |⟪(k : Vector d), a⟫ₘ| ≤ r} :=
  measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

/-- A restricted Lorentz transformation keeps the Minkowski square of a vector, so all vectors of
an orbit have the same Minkowski square. For a four-momentum this is the square of the product of
its mass and the speed of light, so the mass is the same along the orbit. -/
lemma minkowskiProduct_self_eq_of_mem_orbit {p q : Vector d}
    (h : q ∈ MulAction.orbit (restricted d) p) : ⟪q, q⟫ₘ = ⟪p, p⟫ₘ := by
  obtain ⟨Λ, rfl⟩ := MulAction.mem_orbit_iff.mp h
  rw [Subgroup.smul_def, minkowskiProduct_invariant]

/-- If the four-vector `a` is a restricted Lorentz transformation of the four-vector `b`, then
every component `⟪k, b⟫ₘ` of a four-momentum `k` on the orbit of `q` is also the component
`⟪k', a⟫ₘ` of some four-momentum `k'` on that orbit. -/
lemma exists_minkowskiProduct_eq_of_mem_orbit {q a b : Vector d}
    (hab : a ∈ MulAction.orbit (restricted d) b) (k : MulAction.orbit (restricted d) q) :
    ∃ k' : MulAction.orbit (restricted d) q, ⟪(k' : Vector d), a⟫ₘ = ⟪(k : Vector d), b⟫ₘ := by
  obtain ⟨Λ, rfl⟩ := MulAction.mem_orbit_iff.mp hab
  exact ⟨Λ • k, by
    rw [MulAction.orbit.coe_smul, Subgroup.smul_def, Subgroup.smul_def, minkowskiProduct_invariant]⟩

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

/-- Every four-momentum in the orbit of a positive-energy four-momentum that is not spacelike
has positive energy. -/
lemma timeComponent_pos_of_mem_orbit {p q : Vector d} (hp : 0 ≤ ⟪p, p⟫ₘ)
    (ht : 0 < p.timeComponent) (h : q ∈ MulAction.orbit (restricted d) p) :
    0 < q.timeComponent := by
  have hs := sign_timeComponent_eq_of_mem_orbit hp h
  rwa [sign_pos ht, sign_eq_one_iff] at hs

/-- Every four-momentum in the orbit of a four-momentum in the causal future of the origin is also
in the causal future of the origin. -/
lemma causallyFollows_zero_of_mem_orbit {p q : Vector d} (hp : causallyFollows 0 p)
    (h : q ∈ MulAction.orbit (restricted d) p) : causallyFollows 0 q := by
  obtain ⟨Λ, rfl⟩ := MulAction.mem_orbit_iff.mp h
  simpa [Subgroup.smul_def] using
    causallyFollows_lorentzGroup_smul (isOrthochronous_of_restricted Λ) hp

/-- Take a four-momentum `p` and a four-vector `a`, both in the causal future of the origin. For
every four-momentum `q` in the orbit of `p`, the component `⟪q, a⟫ₘ` is at least
`√⟪p, p⟫ₘ * √⟪a, a⟫ₘ`. This is the reverse Cauchy–Schwarz inequality.
O'Neill, Chapter 5, Proposition 30 states it for timelike vectors. Physlib extends it to causal
vectors in `sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows`. -/
lemma sqrt_mul_sqrt_le_minkowskiProduct_of_mem_orbit {p q a : Vector d}
    (hp : causallyFollows 0 p) (ha : causallyFollows 0 a)
    (h : q ∈ MulAction.orbit (restricted d) p) : √⟪p, p⟫ₘ * √⟪a, a⟫ₘ ≤ ⟪q, a⟫ₘ := by
  have hq := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows
    (causallyFollows_zero_of_mem_orbit hp h) ha
  rwa [minkowskiProduct_self_eq_of_mem_orbit h] at hq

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

/-!

## C. Stabilizers of basis vectors

-/

/-- A restricted Lorentz transformation fixes a time or space basis vector exactly when the
corresponding column of its matrix equals that of the identity. This also characterizes the
little group of a momentum equal to that basis vector. -/
lemma mem_stabilizer_basis_iff (ν : Fin 1 ⊕ Fin d) (Λ : restricted d) :
    Λ ∈ MulAction.stabilizer (restricted d) (basis ν) ↔
      ∀ μ, Λ.1.1 μ ν = if ν = μ then 1 else 0 := by
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, LorentzGroup.smul_basis_eq_basis_iff]

end Vector

end Lorentz
