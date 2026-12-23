/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.TachyonicMomentum
/-!

# The momentum orbits of the restricted Lorentz group

## i. Overview

Wigner's classification of the particles starts by sorting the four-momenta into momentum orbits.
Two four-momenta lie in the same orbit when a proper orthochronous Lorentz transformation maps one
to the other. For each orbit one picks a standard momentum. The Lorentz transformations that fix
it form the little group, whose representations give the spin or helicity of the particle.

Every Lorentz transformation keeps the Minkowski square `⟪p, p⟫ₘ` of a four-momentum. An
orthochronous one also keeps the sign of the energy of a four-momentum that is not spacelike. A
spacelike four-momentum can be boosted to an energy of either sign. These invariants are shown in
`LorentzGroup/Restricted/Basic.lean`.

In this module we show that each mass shell, and each tachyonic shell of nonzero mass parameter, is
the orbit of any of its four-momenta. So in `3 + 1` dimensions there are six kinds of orbit, each
with its standard momentum:
- the mass shell `massShell c m` with `0 < m`, the orbit of `restMomentum c m`;
- the negative-energy shell `-(massShell c m)` with `0 < m`, the orbit of `-restMomentum c m`;
- the massless shell `massShell c 0`, the orbit of `masslessMomentum c E 2` for any `0 < E`;
- the negative-energy massless shell `-(massShell c 0)`, the orbit of `-masslessMomentum c E 2`;
- the zero four-momentum, alone in its orbit;
- the tachyonic shell `tachyonicMassShell c m` with `0 < m`, the orbit of
  `tachyonicMomentum c m 2`.

The invariants show that these orbits are all different, and that the mass parameter `m` of an
orbit is fixed by its Minkowski square. The file `LorentzGroup/Restricted/Orbit.lean` builds on
this module to show the converse: the invariants fix the orbit.

Everything here is in `3 + 1` dimensions. The massive shells are orbits in any dimension
(`massShell_eq_orbit_restMomentum`). The massless and tachyonic shells are so far shown to be
single orbits only in `3 + 1` dimensions (`massShell_zero_eq_orbit_masslessMomentum`,
`tachyonicMassShell_eq_orbit_tachyonicMomentum`). With one dimension of space they are not single
orbits: each splits into a left-moving and a right-moving orbit.

## ii. Key results

- `Lorentz.Vector.massShell_eq_orbit_of_mem` : in `3 + 1` dimensions, each mass shell, massive or
  massless, is the orbit of any of its four-momenta.
- `Lorentz.Vector.neg_massShell_eq_orbit_of_mem` : the same for each negative-energy mass shell.
- `Lorentz.Vector.tachyonicMassShell_eq_orbit_of_mem` : in `3 + 1` dimensions, each tachyonic
  shell of nonzero mass parameter is the orbit of any of its four-momenta.
- `Lorentz.Vector.orbit_classification` : in `3 + 1` dimensions, every four-momentum lies in the
  orbit of one of the standard momenta.

## iii. Table of contents

- A. The shells as orbits
- B. The standard momenta

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open LorentzGroup
open scoped Pointwise

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}

/-!

## A. The shells as orbits

-/

/-- In `3 + 1` dimensions, a mass shell, massive or massless, is the orbit of any of its
four-momenta under the restricted Lorentz group. A mass and its absolute value give the same
shell. -/
lemma massShell_eq_orbit_of_mem {p : Vector 3} (hp : p ∈ massShell c m) :
    massShell c m = MulAction.orbit (restricted 3) p := by
  have habs := (massShell_abs (d := 3) c m).symm
  have hk : ∃ k : Vector 3, massShell c m = MulAction.orbit (restricted 3) k := by
    rcases (abs_nonneg m).lt_or_eq with hm | hm
    · exact ⟨restMomentum c |m|, habs.trans (massShell_eq_orbit_restMomentum hm)⟩
    · exact ⟨masslessMomentum c 1 2,
        habs.trans (hm ▸ massShell_zero_eq_orbit_masslessMomentum one_pos)⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk]
  exact (MulAction.orbit_eq_iff.mpr (hk ▸ hp)).symm

/-- In `3 + 1` dimensions, a negative-energy mass shell, massive or massless, is the orbit of any of
its four-momenta under the restricted Lorentz group. -/
lemma neg_massShell_eq_orbit_of_mem {p : Vector 3} (hp : p ∈ -(massShell c m)) :
    -(massShell c m) = MulAction.orbit (restricted 3) p := by
  rw [← orbit_neg_eq_of_massShell_eq_orbit (massShell_eq_orbit_of_mem (Set.mem_neg.mp hp)),
    neg_neg]

/-- In `3 + 1` dimensions and for a nonzero mass parameter, a tachyonic shell is the orbit of any
of its four-momenta under the restricted Lorentz group. A mass parameter and its absolute value
give the same shell. -/
lemma tachyonicMassShell_eq_orbit_of_mem (hm : m ≠ 0) {p : Vector 3}
    (hp : p ∈ tachyonicMassShell c m) :
    tachyonicMassShell c m = MulAction.orbit (restricted 3) p := by
  have hk : tachyonicMassShell c m =
      MulAction.orbit (restricted 3) (tachyonicMomentum c |m| (2 : Fin 3)) := by
    rw [← tachyonicMassShell_eq_orbit_tachyonicMomentum (abs_pos.mpr hm), tachyonicMassShell_abs]
  rw [hk]
  exact (MulAction.orbit_eq_iff.mpr (hk ▸ hp)).symm

open Dimension UnitDependent LTMCTUnitChoices

/-- That a mass shell is the orbit of any of its four-momenta holds in every system of units. -/
lemma massShell_eq_orbit_of_mem_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      p.val ∈ massShell c m.val → massShell c m.val = MulAction.orbit (restricted 3) p.val) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true massShell_eq_orbit_of_mem massShell_eq_orbit_of_mem)

/-- That a negative-energy mass shell is the orbit of any of its four-momenta holds in every system
of units. -/
lemma neg_massShell_eq_orbit_of_mem_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      p.val ∈ -(massShell c m.val) →
        -(massShell c m.val) = MulAction.orbit (restricted 3) p.val) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true neg_massShell_eq_orbit_of_mem neg_massShell_eq_orbit_of_mem)

/-- That a tachyonic shell of nonzero mass parameter is the orbit of any of its four-momenta holds
in every system of units. -/
lemma tachyonicMassShell_eq_orbit_of_mem_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      m.val ≠ 0 → p.val ∈ tachyonicMassShell c m.val →
        tachyonicMassShell c m.val = MulAction.orbit (restricted 3) p.val) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true (fun hm hp => tachyonicMassShell_eq_orbit_of_mem hm hp)
    (fun hm hp => tachyonicMassShell_eq_orbit_of_mem hm hp))

/-!

## B. The standard momenta

-/

/-- Wigner's classification of the momentum orbits in `3 + 1` dimensions. Every four-momentum
lies in the orbit of one standard momentum: a massive particle at rest with positive or negative
energy, a massless particle along the z axis (axis `2`) with positive or negative energy, the zero
four-momentum, or a zero-energy tachyonic momentum along the z axis. The energy `E` of the massless
standard momentum may be any positive value. -/
lemma orbit_classification (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (p : Vector 3) :
    (∃ m, 0 < m ∧ p ∈ MulAction.orbit (restricted 3) (restMomentum c m)) ∨
      (∃ m, 0 < m ∧ p ∈ MulAction.orbit (restricted 3) (-restMomentum c m)) ∨
      p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E 2) ∨
      p ∈ MulAction.orbit (restricted 3) (-masslessMomentum c E 2) ∨
      p = 0 ∨
      (∃ m, 0 < m ∧ p ∈ MulAction.orbit (restricted 3) (tachyonicMomentum c m 2)) := by
  rcases lt_trichotomy ⟪p, p⟫ₘ 0 with hp | hp | hp
  · obtain ⟨m, ⟨hm, hpm⟩, -⟩ := (minkowskiProduct_self_neg_iff c).mp hp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨m, hm, tachyonicMassShell_eq_orbit_tachyonicMomentum hm ▸ hpm⟩))))
  · rcases (minkowskiProduct_self_eq_zero_iff c).mp hp with h | h | h
    · exact Or.inr (Or.inr (Or.inl (massShell_zero_eq_orbit_masslessMomentum hE ▸ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((orbit_neg_masslessMomentum hE).symm ▸ h))))
    · obtain ⟨Λ, rfl⟩ := MulAction.mem_orbit_iff.mp h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rw [Subgroup.smul_def, smul_zero]
  · obtain ⟨m, ⟨hm, h⟩, -⟩ := (minkowskiProduct_self_pos_iff c).mp hp
    rcases h with h | h
    · exact Or.inl ⟨m, hm, massShell_eq_orbit_restMomentum hm ▸ h⟩
    · exact Or.inr (Or.inl ⟨m, hm, (orbit_neg_restMomentum hm).symm ▸ h⟩)

/-- Wigner's classification of the momentum orbits holds in every system of units. -/
lemma orbit_classification_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight)
      (E : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) => 0 < E.val →
      (∃ m, 0 < m ∧ p.val ∈ MulAction.orbit (restricted 3) (restMomentum c m)) ∨
        (∃ m, 0 < m ∧ p.val ∈ MulAction.orbit (restricted 3) (-restMomentum c m)) ∨
        p.val ∈ MulAction.orbit (restricted 3) (masslessMomentum c E.val 2) ∨
        p.val ∈ MulAction.orbit (restricted 3) (-masslessMomentum c E.val 2) ∨
        p.val = 0 ∨
        (∃ m, 0 < m ∧ p.val ∈ MulAction.orbit (restricted 3) (tachyonicMomentum c m 2))) := by
  intro u v
  funext c E p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true (fun hE => orbit_classification _ hE _)
    (fun hE => orbit_classification _ hE _))

end Vector

end Lorentz
