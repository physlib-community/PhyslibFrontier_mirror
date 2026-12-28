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
vector times `√⟪a, a⟫ₘ`. A spacelike one is a Lorentz transformation of the unit vector along any
axis of space times `√(-⟪a, a⟫ₘ)`. This reduces questions about the components of four-momenta
along `a` to the energy or to one momentum component.
Because these invariants cut out each orbit, every orbit is a measurable set of four-momenta. This
lets an integral over an orbit be written as an integral over four-momenta.

The proof writes the orbit of a four-momentum as a mass shell or a tachyonic shell, using the
results of `MomentumOrbit.lean`. Those are proved only in `3 + 1` dimensions, so this module is too.

## ii. Key results

- `Lorentz.Vector.mem_orbit_iff` : in `3 + 1` dimensions, two four-momenta lie in the same orbit
  exactly when they have the same Minkowski square and, unless spacelike, the same sign of energy.
- `Lorentz.Vector.orbit_eq_orbit_iff` : the same, stated as an equality of orbits.
- `Lorentz.Vector.mem_orbit_sqrt_smul_basis_inl` : a future timelike four-vector lies in the
  orbit of a multiple of the time basis vector.
- `Lorentz.Vector.mem_orbit_sqrt_neg_smul_basis_inr` : a spacelike four-vector lies in the orbit
  of a multiple of the unit vector along any axis of space.
- `Lorentz.Vector.measurableSet_orbit` : every momentum orbit is a measurable set, so integrals
  over an orbit are integrals over four-momenta.

## iii. Table of contents

- A. The orbits are fixed by their invariants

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

/-- In `3 + 1` dimensions, a spacelike four-vector `a` is a proper orthochronous Lorentz
transformation of the unit vector along any axis `i` of space times `√(-⟪a, a⟫ₘ)`. -/
lemma mem_orbit_sqrt_neg_smul_basis_inr {a : Vector 3} (ha : ⟪a, a⟫ₘ < 0) (i : Fin 3) :
    a ∈ MulAction.orbit (restricted 3) (√(-⟪a, a⟫ₘ) • basis (Sum.inr i)) := by
  have hsq : ⟪√(-⟪a, a⟫ₘ) • (basis (Sum.inr i) : Vector 3), √(-⟪a, a⟫ₘ) • basis (Sum.inr i)⟫ₘ =
      ⟪a, a⟫ₘ := by
    rw [minkowskiProduct_smul_self, minkowskiProduct_basis_inr_self,
      Real.sq_sqrt (neg_nonneg.2 ha.le), mul_neg_one, neg_neg]
  exact mem_orbit_iff.2 ⟨hsq.symm, Or.inl (hsq.symm ▸ ha)⟩

/-- In `3 + 1` dimensions, every momentum orbit is a measurable set of four-momenta. It is cut out
by its Minkowski square and, unless spacelike, the sign of its energy. -/
lemma measurableSet_orbit (p : Vector 3) : MeasurableSet (MulAction.orbit (restricted 3) p) := by
  have hsq : Measurable fun q : Vector 3 => ⟪q, q⟫ₘ := by
    have := (minkowskiProduct (d := 3)).continuous₂
    fun_prop
  have ht : Measurable fun q : Vector 3 => q.timeComponent := by
    simp only [timeComponent_eq_apply_inl_zero]
    exact (coordCLM _).continuous.measurable
  have h : MulAction.orbit (restricted 3) p = {q | ⟪q, q⟫ₘ = ⟪p, p⟫ₘ} ∩ ({_q | ⟪p, p⟫ₘ < 0} ∪
      {q | SignType.sign q.timeComponent = SignType.sign p.timeComponent}) :=
    Set.ext fun q => mem_orbit_iff
  rw [h]
  refine (measurableSet_eq_fun hsq measurable_const).inter ((MeasurableSet.const _).union ?_)
  rcases lt_trichotomy p.timeComponent 0 with h0 | h0 | h0
  · simp only [sign_neg h0, sign_eq_neg_one_iff]
    exact measurableSet_lt ht measurable_const
  · simp only [h0, sign_zero, sign_eq_zero_iff]
    exact measurableSet_eq_fun ht measurable_const
  · simp only [sign_pos h0, sign_eq_one_iff]
    exact measurableSet_lt measurable_const ht

end Vector

end Lorentz
