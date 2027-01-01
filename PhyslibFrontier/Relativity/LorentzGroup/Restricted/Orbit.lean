/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MomentumOrbit
/-!

# The orbits of the restricted Lorentz group are fixed by their invariants

## i. Overview

A proper orthochronous Lorentz transformation keeps the Minkowski square `⟪p, p⟫ₘ` of a
four-momentum. It also keeps the sign of the energy of a four-momentum that is not spacelike
(`Restricted/Basic.lean`). In this module we show that in `3 + 1` dimensions these invariants are
all there is. Two four-momenta lie in the same orbit exactly when they have the same Minkowski
square and, unless they are spacelike, energies of the same sign. So the six kinds of momentum
orbit listed in `Tensors/RealTensor/MassShell/MomentumOrbit.lean` are all different.
In particular, a future timelike four-vector `a` is a Lorentz transformation of the time basis
vector times `√⟪a, a⟫ₘ`. A future null one is a Lorentz transformation of the time basis vector
plus the unit vector along any axis of space. A spacelike one is a Lorentz transformation of the
unit vector along any axis of space times `√(-⟪a, a⟫ₘ)`. This reduces questions about the
components of four-momenta along `a` to the energy, to one momentum component, or to their
difference.
Because these invariants cut out each orbit, every orbit is a countable intersection of open sets
of four-momenta. So it is a measurable set of four-momenta. This lets an integral over an orbit be
written as an integral over four-momenta. It also makes the orbit a Polish space. A Polish space
is a separable space whose topology comes from a complete metric. For every measure on such a
space, a measurable set of finite measure has compact subsets of measure as close to its own as
we like. This property, inner regularity, is what is needed to show that a one-particle state
changes continuously under Lorentz transformations (`InducedUnitaryRepresentation.lean`, via
Mathlib's `Continuous.compMeasurePreservingLp`).

Parity reverses the momentum and keeps the Minkowski square and the energy. So it keeps every
orbit, although it is not a restricted Lorentz transformation.

The proof writes the orbit of a four-momentum as a mass shell or a tachyonic shell, using the
results of `MomentumOrbit.lean`. Those are proved only in `3 + 1` dimensions, so this module is too.

## ii. Key results

- `Lorentz.Vector.mem_orbit_iff` : in `3 + 1` dimensions, two four-momenta lie in the same orbit
  exactly when they have the same Minkowski square and, unless spacelike, the same sign of energy.
- `Lorentz.Vector.orbit_eq_orbit_iff` : the same, stated as an equality of orbits.
- `Lorentz.Vector.mem_orbit_sqrt_smul_basis_inl` : a future timelike four-vector lies in the
  orbit of a multiple of the time basis vector.
- `Lorentz.Vector.mem_orbit_basis_inl_add_basis_inr` : a future null four-vector lies in the
  orbit of the sum of the time basis vector and the unit vector along any axis of space.
- `Lorentz.Vector.smul_basis_inl_add_smul_basis_inr_mem_orbit` : a four-vector with positive time
  component `t` and spatial component `s` along one axis lies on the orbit of a four-momentum of
  positive energy and Minkowski square `t ^ 2 - s ^ 2`.
- `Lorentz.Vector.exists_minkowskiProduct_eq_of_pos_of_minkowskiProduct_self_eq_zero` : on a
  future timelike or null orbit, every positive value occurs as the component of a four-momentum
  along a future null four-vector.
- `Lorentz.Vector.exists_minkowskiProduct_eq_of_pos` : take a future timelike or null orbit and a
  future timelike or null four-vector, at least one of them null. Every positive value occurs as
  the component of a four-momentum of the orbit along the four-vector.
- `Lorentz.Vector.mem_orbit_sqrt_neg_smul_basis_inr` : a spacelike four-vector lies in the orbit
  of a multiple of the unit vector along any axis of space.
- `Lorentz.Vector.isGδ_orbit` : every momentum orbit is a countable intersection of open sets.
- `Lorentz.Vector.measurableSet_orbit` : every momentum orbit is a measurable set, so integrals
  over an orbit are integrals over four-momenta.
- `Lorentz.Vector.instPolishSpaceOrbit` : every momentum orbit is a Polish space.
- `Lorentz.Vector.parity_smul_mem_orbit` : reversing the momentum keeps a four-momentum in its
  orbit.

## iii. Table of contents

- A. The orbits are fixed by their invariants
- B. Parity keeps each orbit

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open LorentzGroup

/-!

## A. The orbits are fixed by their invariants

-/

/-- In `3 + 1` dimensions, the four-momentum `q` lies in the orbit of `p` exactly when it has the
same Minkowski square and, unless `p` is spacelike, energy of the same sign. So the Minkowski
square and the sign of the energy label the momentum orbits.

The proof writes the orbit of `p` as a mass shell or a tachyonic shell. The statement does not
involve the speed of light or a mass. So the proof may take the speed of light to be `1` when it
uses the shells. -/
lemma mem_orbit_iff {p q : Vector 3} :
    q ∈ MulAction.orbit (restricted 3) p ↔ ⟪q, q⟫ₘ = ⟪p, p⟫ₘ ∧
      (⟪p, p⟫ₘ < 0 ∨ SignType.sign q.timeComponent = SignType.sign p.timeComponent) := by
  refine ⟨fun h => ⟨minkowskiProduct_self_eq_of_mem_orbit h, ?_⟩, fun ⟨hsq, h⟩ => ?_⟩
  · rcases lt_or_ge ⟪p, p⟫ₘ 0 with hp | hp
    · exact Or.inl hp
    · exact Or.inr (sign_timeComponent_eq_of_mem_orbit hp h)
  rcases lt_or_ge ⟪p, p⟫ₘ 0 with hp | hp
  · obtain ⟨m, ⟨hm, hpm⟩, -⟩ := (minkowskiProduct_self_neg_iff (p := p) 1).mp hp
    rw [← tachyonicMassShell_eq_orbit_of_mem hm.ne' hpm, mem_tachyonicMassShell_iff, hsq]
    exact hpm
  have hsign := h.resolve_left hp.not_gt
  have hpm : ⟪p, p⟫ₘ = (√⟪p, p⟫ₘ * (1 : SpeedOfLight).val) ^ 2 := by
    rw [SpeedOfLight.val_one, mul_one, Real.sq_sqrt hp]
  rcases lt_trichotomy p.timeComponent 0 with h0 | h0 | h0
  · have hq0 : q.timeComponent < 0 := by rwa [sign_neg h0, sign_eq_neg_one_iff] at hsign
    rw [← neg_massShell_eq_orbit_of_mem (m := √⟪p, p⟫ₘ) (c := 1)
      (mem_neg_massShell_iff.mpr ⟨hpm, h0⟩)]
    exact mem_neg_massShell_iff.mpr ⟨hsq.trans hpm, hq0⟩
  · have hq0 : q.timeComponent = 0 := by rwa [h0, sign_zero, sign_eq_zero_iff] at hsign
    rw [eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero (hsq ▸ hp) hq0,
      eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero hp h0]
    exact MulAction.mem_orbit_self 0
  · have hq0 : 0 < q.timeComponent := by rwa [sign_pos h0, sign_eq_one_iff] at hsign
    rw [← massShell_eq_orbit_of_mem (m := √⟪p, p⟫ₘ) (c := 1) ⟨hpm, h0⟩]
    exact ⟨hsq.trans hpm, hq0⟩

/-- In `3 + 1` dimensions, two four-momenta have the same orbit exactly when they have the same
Minkowski square and, unless spacelike, energies of the same sign. -/
lemma orbit_eq_orbit_iff {p q : Vector 3} :
    MulAction.orbit (restricted 3) q = MulAction.orbit (restricted 3) p ↔ ⟪q, q⟫ₘ = ⟪p, p⟫ₘ ∧
      (⟪p, p⟫ₘ < 0 ∨ SignType.sign q.timeComponent = SignType.sign p.timeComponent) := by
  rw [MulAction.orbit_eq_iff, mem_orbit_iff]

/-- In `3 + 1` dimensions, a future timelike four-vector `a` is a proper orthochronous Lorentz
transformation of the time basis vector times `√⟪a, a⟫ₘ`. -/
lemma mem_orbit_sqrt_smul_basis_inl {a : Vector 3} (ha : 0 < ⟪a, a⟫ₘ)
    (ht : 0 < a.timeComponent) :
    a ∈ MulAction.orbit (restricted 3) (√⟪a, a⟫ₘ • basis (Sum.inl 0)) := by
  refine mem_orbit_iff.2 ⟨?_, Or.inr ?_⟩
  · rw [minkowskiProduct_smul_self, minkowskiProduct_basis_inl_self, mul_one, Real.sq_sqrt ha.le]
  · rw [timeComponent_smul, timeComponent_basis_sum_inl, mul_one, sign_pos ht,
      sign_pos (Real.sqrt_pos.2 ha)]

/-- In `3 + 1` dimensions, a future null four-vector `a` is a proper orthochronous Lorentz
transformation of the sum of the time basis vector and the unit vector along any axis `i` of
space. -/
lemma mem_orbit_basis_inl_add_basis_inr {a : Vector 3} (ha : ⟪a, a⟫ₘ = 0)
    (ht : 0 < a.timeComponent) (i : Fin 3) :
    a ∈ MulAction.orbit (restricted 3) (basis (Sum.inl 0) + basis (Sum.inr i)) := by
  have hsq : ⟪(basis (Sum.inl 0) + basis (Sum.inr i) : Vector 3),
      basis (Sum.inl 0) + basis (Sum.inr i)⟫ₘ = 0 := by
    rw [minkowskiProduct_basis_inl_add_basis_inr, timeComponent_add, timeComponent_basis_sum_inl,
      timeComponent_basis_sum_inr, spatialPart_add, spatialPart_basis_inl, spatialPart_basis_inr]
    simp
  refine mem_orbit_iff.2 ⟨hsq ▸ ha, Or.inr ?_⟩
  rw [timeComponent_add, timeComponent_basis_sum_inl, timeComponent_basis_sum_inr, add_zero,
    sign_pos ht, sign_pos one_pos]

/-- In `3 + 1` dimensions, a four-vector with positive time component `t`, spatial component `s`
along the axis `i` and no other components lies on the orbit of a four-momentum `p` of positive
energy whenever `t ^ 2 - s ^ 2` is the Minkowski square of `p`. -/
lemma smul_basis_inl_add_smul_basis_inr_mem_orbit {p : Vector 3} (htp : 0 < p.timeComponent)
    {t s : ℝ} (ht : 0 < t) (hts : t ^ 2 - s ^ 2 = ⟪p, p⟫ₘ) (i : Fin 3) :
    t • basis (Sum.inl 0) + s • basis (Sum.inr i) ∈ MulAction.orbit (restricted 3) p := by
  have hc : ⟪t • (basis (Sum.inl 0) : Vector 3), s • basis (Sum.inr i)⟫ₘ = 0 := by
    simp
  have hsq : ⟪(t • basis (Sum.inl 0) + s • basis (Sum.inr i) : Vector 3),
      t • basis (Sum.inl 0) + s • basis (Sum.inr i)⟫ₘ = ⟪p, p⟫ₘ := by
    rw [minkowskiProduct_add_self, minkowskiProduct_smul_self, minkowskiProduct_smul_self, hc,
      minkowskiProduct_basis_inl_self, minkowskiProduct_basis_inr_self, ← hts]
    ring
  have hkt : (t • basis (Sum.inl 0) + s • basis (Sum.inr i) : Vector 3).timeComponent = t := by
    simp
  exact mem_orbit_iff.2 ⟨hsq, Or.inr (by rw [hkt, sign_pos ht, sign_pos htp])⟩

/-- In `3 + 1` dimensions, take a four-momentum `p` that is future timelike or future null, and a
future null four-vector `b`. Then every positive real number `r` is the component `⟪k, b⟫ₘ` of a
four-momentum `k` on the orbit of `p`. -/
lemma exists_minkowskiProduct_eq_of_pos_of_minkowskiProduct_self_eq_zero {p b : Vector 3}
    (hp : 0 ≤ ⟪p, p⟫ₘ) (htp : 0 < p.timeComponent) (hb : ⟪b, b⟫ₘ = 0)
    (htb : 0 < b.timeComponent) {r : ℝ} (hr : 0 < r) :
    ∃ k : MulAction.orbit (restricted 3) p, ⟪(k : Vector 3), b⟫ₘ = r := by
  have ht : 0 < (⟪p, p⟫ₘ + r ^ 2) / (2 * r) := by positivity
  have hts : ((⟪p, p⟫ₘ + r ^ 2) / (2 * r)) ^ 2 - ((⟪p, p⟫ₘ - r ^ 2) / (2 * r)) ^ 2 = ⟪p, p⟫ₘ := by
    field_simp
    ring
  obtain ⟨k, hk⟩ := exists_minkowskiProduct_eq_of_mem_orbit
    (mem_orbit_basis_inl_add_basis_inr hb htb 0)
    ⟨_, smul_basis_inl_add_smul_basis_inr_mem_orbit htp ht hts 0⟩
  refine ⟨k, ?_⟩
  rw [hk, minkowskiProduct_basis_inl_add_basis_inr]
  simp only [Fin.isValue, apply_add, apply_smul, basis_apply, ↓reduceIte, mul_one, reduceCtorEq,
    mul_zero, add_zero, zero_add]
  field_simp
  ring

/-- In `3 + 1` dimensions, take a four-momentum `q` and a four-vector `a`, each future timelike or
future null. Suppose at least one of them is null. Then every positive real number `r` is the
component `⟪k, a⟫ₘ` of a four-momentum `k` on the orbit of `q`. -/
lemma exists_minkowskiProduct_eq_of_pos {q a : Vector 3} (hq : 0 ≤ ⟪q, q⟫ₘ)
    (htq : 0 < q.timeComponent) (ha : 0 ≤ ⟪a, a⟫ₘ) (hta : 0 < a.timeComponent)
    (hqa : ⟪q, q⟫ₘ = 0 ∨ ⟪a, a⟫ₘ = 0) {r : ℝ} (hr : 0 < r) :
    ∃ k : MulAction.orbit (restricted 3) q, ⟪(k : Vector 3), a⟫ₘ = r := by
  rcases hqa with hq0 | ha0
  · obtain ⟨b, hb⟩ := exists_minkowskiProduct_eq_of_pos_of_minkowskiProduct_self_eq_zero
      ha hta hq0 htq hr
    obtain ⟨Λ, hΛ⟩ := MulAction.mem_orbit_iff.1 b.2
    refine ⟨⟨Λ⁻¹ • q, MulAction.mem_orbit q Λ⁻¹⟩, ?_⟩
    rw [← minkowskiProduct_invariant _ _ (Λ : LorentzGroup 3), ← Subgroup.smul_def,
      ← Subgroup.smul_def, smul_inv_smul, hΛ, minkowskiProduct_symm, hb]
  · exact exists_minkowskiProduct_eq_of_pos_of_minkowskiProduct_self_eq_zero hq htq ha0 hta hr

/-- In `3 + 1` dimensions, a spacelike four-vector `a` is a proper orthochronous Lorentz
transformation of the unit vector along any axis `i` of space times `√(-⟪a, a⟫ₘ)`. -/
lemma mem_orbit_sqrt_neg_smul_basis_inr {a : Vector 3} (ha : ⟪a, a⟫ₘ < 0) (i : Fin 3) :
    a ∈ MulAction.orbit (restricted 3) (√(-⟪a, a⟫ₘ) • basis (Sum.inr i)) := by
  have hsq : ⟪√(-⟪a, a⟫ₘ) • (basis (Sum.inr i) : Vector 3), √(-⟪a, a⟫ₘ) • basis (Sum.inr i)⟫ₘ =
      ⟪a, a⟫ₘ := by
    rw [minkowskiProduct_smul_self, minkowskiProduct_basis_inr_self,
      Real.sq_sqrt (neg_nonneg.2 ha.le), mul_neg_one, neg_neg]
  exact mem_orbit_iff.2 ⟨hsq.symm, Or.inl (hsq.symm ▸ ha)⟩

/-- In `3 + 1` dimensions, every momentum orbit is a countable intersection of open sets of
four-momenta. -/
lemma isGδ_orbit (p : Vector 3) : IsGδ (MulAction.orbit (restricted 3) p) := by
  have hsq : Continuous fun q : Vector 3 => ⟪q, q⟫ₘ := by
    have := (minkowskiProduct (d := 3)).continuous₂
    fun_prop
  have ht : Continuous fun q : Vector 3 => q.timeComponent := by
    simp only [timeComponent_eq_apply_inl_zero]
    exact (coordCLM _).continuous
  have h : MulAction.orbit (restricted 3) p = {q | ⟪q, q⟫ₘ = ⟪p, p⟫ₘ} ∩ ({_q | ⟪p, p⟫ₘ < 0} ∪
      {q | SignType.sign q.timeComponent = SignType.sign p.timeComponent}) :=
    Set.ext fun q => mem_orbit_iff
  rw [h]
  refine (isClosed_eq hsq continuous_const).isGδ.inter (IsGδ.union ?_ ?_)
  · by_cases h0 : ⟪p, p⟫ₘ < 0
    · simp only [h0, Set.ofPred_true]
      exact IsGδ.univ
    · simp only [h0, Set.ofPred_false]
      exact IsGδ.empty
  rcases lt_trichotomy p.timeComponent 0 with h0 | h0 | h0
  · simp only [sign_neg h0, sign_eq_neg_one_iff]
    exact (isOpen_lt ht continuous_const).isGδ
  · simp only [h0, sign_zero, sign_eq_zero_iff]
    exact (isClosed_eq ht continuous_const).isGδ
  · simp only [sign_pos h0, sign_eq_one_iff]
    exact (isOpen_lt continuous_const ht).isGδ

/-- In `3 + 1` dimensions, every momentum orbit is a measurable set of four-momenta. -/
lemma measurableSet_orbit (p : Vector 3) : MeasurableSet (MulAction.orbit (restricted 3) p) :=
  (isGδ_orbit p).measurableSet

/-- In `3 + 1` dimensions, every momentum orbit is a Polish space, a separable space with a
complete metric giving its topology. -/
instance instPolishSpaceOrbit (p : Vector 3) : PolishSpace (MulAction.orbit (restricted 3) p) :=
  (isGδ_orbit p).polishSpace

/-!

## B. Parity keeps each orbit

-/

/-- In `3 + 1` dimensions, reversing the momentum of a four-momentum keeps it in its orbit. -/
lemma parity_smul_mem_orbit {p q : Vector 3} (h : p ∈ MulAction.orbit (restricted 3) q) :
    (parity : LorentzGroup 3) • p ∈ MulAction.orbit (restricted 3) q := by
  obtain ⟨hsq, hs⟩ := mem_orbit_iff.1 h
  exact mem_orbit_iff.2 ⟨by rw [minkowskiProduct_invariant, hsq], by
    rwa [timeComponent_parity_smul]⟩

end Vector

end Lorentz
