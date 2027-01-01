/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.IsCollisionInvariant.SpatialTransferChange
/-!

# Collision invariants are additive functions of the four-momentum plus a constant

## i. Overview

A one-particle quantity is a collision invariant when it is conserved in every elastic
scattering of two particles of the same mass `m`. In two or more space dimensions, and for a
nonzero mass, we show that the collision invariants are exactly the quantities which on the mass
shell are an additive function of the four-momentum plus a constant. No continuity is assumed
here.

A collision invariant is already known to be an additive function of the momentum plus a
function `h` of the energy, and `h` is itself a collision invariant. Let `M = |m c|` be the time
component of the four-momentum at rest, where `c` is the speed of light. Two particles with time
components `x` and `y` and suitable momenta can scatter into one particle at rest and one with
time component `x + y - M`. So `h x + h y = h (x + y - M) + h M`. This says that `h` is an
additive function of the energy plus a constant. The momenta needed exist only in two or more
space dimensions.

## ii. Key results

- `Lorentz.Vector.IsCollisionInvariant.add_eq_add_of_comp_timeComponent` : the scattering relation
  obeyed by a collision invariant depending only on the energy.
- `Lorentz.Vector.IsCollisionInvariant.exists_eq_addMonoidHom_timeComponent_add_const` : a
  collision invariant depending only on the energy is additive in the energy plus a constant.
- `Lorentz.Vector.isCollisionInvariant_iff_exists_eq_addMonoidHom_add_const` : the collision
  invariants are the additive functions of the four-momentum plus a constant.

## iii. Table of contents

- A. Quantities depending only on the energy
- B. All collision invariants

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum in elastic scattering
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}
variable {A : Type*} [AddCommGroup A] {q : Vector d → A}

/-!

## A. Quantities depending only on the energy

-/

/-- In two or more space dimensions, a collision invariant of particles of nonzero mass `m`
depending only on the energy takes the same total on particles with time components `x` and `y` as
on a particle with time component `x + y - |m c|` and a particle at rest, where `c` is the speed of
light. -/
lemma IsCollisionInvariant.add_eq_add_of_comp_timeComponent {h : ℝ → A}
    (hh : IsCollisionInvariant c m (fun p : Vector d => h p.timeComponent)) (hm : m ≠ 0)
    (hd : 2 ≤ d) {x y : ℝ} (hx : |m * c.val| ≤ x) (hy : |m * c.val| ≤ y) :
    h x + h y = h (x + y - |m * c.val|) + h |m * c.val| := by
  obtain ⟨p, hp, k, hk, p', hp', k', hk', hpk, hpx, hky, hpE, hkE, -⟩ :=
    exists_mem_massShell_add_eq_add_of_le (c := c) hm hd hx hy
  have key := hh hp hk hp' hk' hpk
  simpa only [hpx, hky, hpE, hkE] using key

/-- In two or more space dimensions, a collision invariant depending only on the energy is, on the
mass shell of a nonzero mass, an additive function of the energy plus a constant. -/
lemma IsCollisionInvariant.exists_eq_addMonoidHom_timeComponent_add_const {h : ℝ → A}
    (hh : IsCollisionInvariant c m (fun p : Vector d => h p.timeComponent)) (hm : m ≠ 0)
    (hd : 2 ≤ d) : ∃ f : ℝ →+ A, ∃ b : A, ∀ p ∈ (massShell c m : Set (Vector d)),
      h p.timeComponent = f p.timeComponent + b := by
  set M := |m * c.val| with hM
  set H : ℝ → A := fun s => h (M + s) - h M with hH
  have hadd (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : H (s + t) = H s + H t := by
    have key := hh.add_eq_add_of_comp_timeComponent hm hd (x := M + s) (y := M + t)
      (le_add_of_nonneg_right hs) (le_add_of_nonneg_right ht)
    rw [← hM, show M + s + (M + t) - M = M + (s + t) by ring] at key
    simp only [hH]
    rw [sub_add_sub_comm, key, add_sub_add_right_eq_sub]
  set τ : ℝ → A := fun t => H (max t 0) - H (max (-t) 0)
  have hτ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : τ (a - b) = H a - H b := by
    have h0 (t : ℝ) : 0 ≤ max t 0 := le_max_right _ _
    rw [sub_eq_sub_iff_add_eq_add, ← hadd _ _ (h0 _) hb, ← hadd _ _ ha (h0 _)]
    refine congrArg H ?_
    have := max_zero_sub_max_neg_zero_eq_self (a - b)
    linarith
  have hτadd (s t : ℝ) : τ (s + t) = τ s + τ t := by
    have h0 (t : ℝ) : 0 ≤ max t 0 := le_max_right _ _
    have hst : s + t = (max s 0 + max t 0) - (max (-s) 0 + max (-t) 0) := by
      rw [add_sub_add_comm, max_zero_sub_max_neg_zero_eq_self,
        max_zero_sub_max_neg_zero_eq_self]
    rw [hst, hτ _ _ (add_nonneg (h0 _) (h0 _)) (add_nonneg (h0 _) (h0 _)),
      hadd _ _ (h0 _) (h0 _), hadd _ _ (h0 _) (h0 _), add_sub_add_comm]
  refine ⟨AddMonoidHom.mk' τ hτadd, h M - τ M, fun p hp => ?_⟩
  have hE : M ≤ p.timeComponent := by
    rw [timeComponent_eq_sqrt_of_mem_massShell hp, hM, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hsub : τ (p.timeComponent - M) = H (p.timeComponent - M) := by
    have := hτ (p.timeComponent - M) 0 (sub_nonneg.mpr hE) le_rfl
    simpa [hH] using this
  have hmap := map_sub (AddMonoidHom.mk' τ hτadd) p.timeComponent M
  simp only [AddMonoidHom.mk'_apply] at hmap ⊢
  rw [hsub] at hmap
  simp only [hH, add_sub_cancel] at hmap
  rw [sub_eq_iff_eq_add] at hmap
  rw [hmap]
  abel

/-!

## B. All collision invariants

-/

/-- In two or more space dimensions, a one-particle quantity is a collision invariant on the mass
shell of a nonzero mass exactly when it is there an additive function of the four-momentum plus a
constant. -/
lemma isCollisionInvariant_iff_exists_eq_addMonoidHom_add_const (hm : m ≠ 0) (hd : 2 ≤ d) :
    IsCollisionInvariant c m q ↔ ∃ f : Vector d →+ A, ∃ b : A,
      ∀ p ∈ (massShell c m : Set (Vector d)), q p = f p + b := by
  constructor
  · intro hq
    obtain ⟨h, hqh⟩ := hq.exists_eq_spatialTransferChange_add hm hd
    have hh : IsCollisionInvariant c m (fun p : Vector d => h p.timeComponent) :=
      (hq.sub_spatialTransferChange hm hd).congr fun p hp => by
        dsimp only
        rw [hqh p hp, add_sub_cancel_left]
    obtain ⟨τ, b, hτ⟩ := hh.exists_eq_addMonoidHom_timeComponent_add_const hm hd
    refine ⟨(hq.spatialTransferChangeHom hm hd).comp (spatialCLM d).toLinearMap.toAddMonoidHom +
      τ.comp (temporalCLM d).toLinearMap.toAddMonoidHom, b, fun p hp => ?_⟩
    rw [hqh p hp, hτ p hp, ← add_assoc]
    rfl
  · rintro ⟨f, b, h⟩
    exact ((isCollisionInvariant_addMonoidHom f).add_const b).congr fun p hp => (h p hp).symm

end Vector

end Lorentz
