/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ResonantFrequency
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.SatisfiesBoundaryCondition.Basic
/-!

# The modes of a plane-parallel cavity along the `x`-axis

## i. Overview

The modes of a cavity are the standing waves which fit between its mirrors. A laser emits light in
the modes of its cavity. In this module we find them for the cavity
`PlaneParallelCavity.normalX`, whose mirrors are the planes `x 0 = -L` and `x 0 = 0`. Here `L` is
the length of the cavity and `x 0` the `x`-coordinate of a point `x`.

The mode `m` is the standing wave `PlaneMirror.standingWaveX` with `m` half wavelengths between the
mirrors. Its electric field oscillates at the resonant frequency
`PlaneParallelCavity.resonantFrequency`. No energy flows through the mirrors.

## ii. Key results

- `PlaneParallelCavity.modeX` : the mode with `m` half wavelengths between the mirrors.
- `PlaneParallelCavity.modeX_isExtrema` : the modes solve Maxwell's equations in vacuum.
- `PlaneParallelCavity.modeX_satisfiesBoundaryCondition` : the modes meet the boundary conditions
  on both mirrors.
- `PlaneParallelCavity.exists_standingWaveX_eq_modeX` : every standing wave which fits into the
  cavity is one of the modes.
- `PlaneParallelCavity.modeX_electricField_succ` : the electric field of the mode `m` oscillates at
  the `m`-th resonant frequency of the cavity.
- `PlaneParallelCavity.modeX_poyntingVector_eq_zero_of_mem_plane_or_mem_secondPlane` : no energy
  flows through the mirrors.

## iii. Table of contents

- A. The modes
- B. The boundary conditions at the mirrors
- C. The electric field of a mode
- D. The energy flow at the mirrors

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.6 (Resonant Cavities: standing
  waves between two conducting end faces, with `k d = p π` for end faces a distance `d` apart).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ElectromagneticPotential PlaneMirror

namespace PlaneParallelCavity

variable {d : ℕ}

/-!

## A. The modes

-/

/-- The mode `m` of the cavity `PlaneParallelCavity.normalX` of length `L` along the `x`-axis. It
is the standing wave with `m` half wavelengths between the mirrors. So its wave number is `m * π`
divided by the length of the cavity. The amplitudes `E₀` and phases `φ` are those of the wave
travelling towards the first mirror, which passes through the origin. -/
noncomputable def modeX (𝓕 : FreeSpace) (L : ℝ) (hL : 0 < L) (m : ℕ) (E₀ φ : Fin d → ℝ) :
    ElectromagneticPotential d.succ :=
  standingWaveX 𝓕 (m * Real.pi / (normalX L hL : PlaneParallelCavity d.succ).length) E₀ φ

lemma modeX_def (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) (m : ℕ) (E₀ φ : Fin d → ℝ) :
    modeX 𝓕 L hL m E₀ φ =
      standingWaveX 𝓕 (m * Real.pi / (normalX L hL : PlaneParallelCavity d.succ).length) E₀ φ :=
  rfl

open ContDiff in
lemma modeX_contDiff (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) (m : ℕ) (E₀ φ : Fin d → ℝ) :
    ContDiff ℝ ∞ (modeX 𝓕 L hL m E₀ φ) := by
  rw [modeX_def, normalX_length, standingWaveX_def]
  have h := harmonicWaveX_contDiff ∞ 𝓕 (m * Real.pi / L) E₀ φ
  exact h.add (PlaneMirror.normalX.imagePotential_contDiff h)

/-- The modes of the cavity of length `L`, with a nonzero number `m` of half wavelengths between
the mirrors, solve Maxwell's equations in vacuum. -/
lemma modeX_isExtrema (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : m ≠ 0)
    (E₀ φ : Fin d → ℝ) : IsExtrema 𝓕 (modeX 𝓕 L hL m E₀ φ) 0 := by
  rw [modeX_def, normalX_length]
  exact standingWaveX_isExtrema 𝓕 (by positivity) E₀ φ

/-!

## B. The boundary conditions at the mirrors

-/

/-- The modes of the cavity of length `L`, with a nonzero number `m` of half wavelengths between
the mirrors, meet the boundary conditions on both mirrors. -/
lemma modeX_satisfiesBoundaryCondition (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : m ≠ 0)
    (E₀ φ : Fin d → ℝ) :
    (normalX L hL).SatisfiesBoundaryCondition ((modeX 𝓕 L hL m E₀ φ).electricField 𝓕.c) := by
  refine ⟨standingWaveX_satisfiesBoundaryCondition 𝓕 _ E₀ φ, fun t x hx v _ => ?_⟩
  have hxm : m * Real.pi / L * x 0 = (-m : ℤ) * Real.pi := by
    rw [(mem_normalX_secondPlane_iff hL).mp hx]
    push_cast
    field_simp
  rw [modeX_def, normalX_length, standingWaveX_electricField_eq_zero_of_mul_eq_int_mul_pi 𝓕
    (by positivity) E₀ φ hxm, inner_zero_left]

/-- Take a standing wave of positive wave number `k`, whose amplitudes `E₀` are not all zero. If it
meets the boundary conditions of the cavity of length `L`, it is one of the modes of the cavity. -/
lemma exists_standingWaveX_eq_modeX (𝓕 : FreeSpace) {k : ℝ} (hk : 0 < k) {E₀ : Fin d → ℝ}
    (hE₀ : E₀ ≠ 0) (φ : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (h : (normalX L hL).SatisfiesBoundaryCondition
      ((standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c)) :
    ∃ m : ℕ, m ≠ 0 ∧ standingWaveX 𝓕 k E₀ φ = modeX 𝓕 L hL m E₀ φ := by
  obtain ⟨m, hm⟩ := (standingWaveX_satisfiesBoundaryCondition_iff 𝓕 hk.ne' hE₀ φ hL).mp h
  have hm0 : 0 < m := by
    have : 0 < (m : ℝ) * Real.pi := hm ▸ mul_pos hk hL
    exact_mod_cast pos_of_mul_pos_left this Real.pi_pos.le
  lift m to ℕ using hm0.le
  refine ⟨m, by simpa using hm0.ne', ?_⟩
  rw [modeX_def, normalX_length, ← Int.cast_natCast (R := ℝ) m, ← hm,
    mul_div_cancel_right₀ _ hL.ne']

/-!

## C. The electric field of a mode

-/

/-- Component `i.succ` of the electric field of the mode `m`, the `i`-th component along the
mirrors, oscillates in time at the `m`-th resonant frequency of the cavity. Here `t.val` is the
time `t` as a real number. `E₀ i` and `φ i` are the amplitude and phase of this component of the
wave travelling towards the first mirror. `L` is the length of the cavity and `x 0` the
`x`-coordinate of the point `x`. -/
lemma modeX_electricField_succ (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : m ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) (i : Fin d) :
    (modeX 𝓕 L hL m E₀ φ).electricField 𝓕.c t x i.succ =
      2 * E₀ i * Real.sin (2 * Real.pi *
        (normalX L hL : PlaneParallelCavity d.succ).resonantFrequency 𝓕.c m * t.val + φ i) *
          Real.sin (m * Real.pi * x 0 / L) := by
  rw [modeX_def, normalX_length, standingWaveX_electricField_succ _ (by positivity),
    two_pi_mul_resonantFrequency, normalX_length, div_mul_eq_mul_div _ _ (x 0)]

/-!

## D. The energy flow at the mirrors

-/

/-- No energy flows through the two mirrors of the cavity of length `L`, so a mode keeps its energy
between them. -/
lemma modeX_poyntingVector_eq_zero_of_mem_plane_or_mem_secondPlane (𝓕 : FreeSpace) {L : ℝ}
    (hL : 0 < L) {m : ℕ} (hm : m ≠ 0) (E₀ φ : Fin d → ℝ) (t : Time) {x : Space d.succ}
    (hx : x ∈ (normalX L hL).mirror.plane ∨ x ∈ (normalX L hL).secondPlane) :
    (modeX 𝓕 L hL m E₀ φ).poyntingVector 𝓕 t x = 0 := by
  rw [modeX_def, normalX_length]
  have hk : m * Real.pi / L ≠ 0 := by positivity
  rcases hx with hx | hx
  · have h0 : x 0 = 0 := by
      simpa [normalX_mirror, normalX_normal_unit] using (mem_plane_iff _).mp hx
    exact standingWaveX_poyntingVector_eq_zero_of_mul_eq_int_mul_pi_div_two 𝓕 hk E₀ φ
      (m := 0) (by simp [h0]) t
  · refine standingWaveX_poyntingVector_eq_zero_of_mul_eq_int_mul_pi_div_two 𝓕 hk E₀ φ
      (m := -2 * m) ?_ t
    rw [(mem_normalX_secondPlane_iff hL).mp hx]
    push_cast
    field_simp

end PlaneParallelCavity

end Electromagnetism
