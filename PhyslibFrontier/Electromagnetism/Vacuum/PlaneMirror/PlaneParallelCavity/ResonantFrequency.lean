/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SpeedOfLight
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.Basic
/-!

# The resonant frequencies of a plane-parallel cavity

## i. Overview

Light waves of only certain frequencies fit between the mirrors of a cavity. These are its
resonant frequencies. The electric field must vanish along both mirrors, so a whole number `m` of
half wavelengths must fit between them. Let `C` be a cavity, and `C.length` the distance between
its mirrors. The frequency is then `m * c / (2 * C.length)`, where `c` is the speed of light. In
this module we define these frequencies. The standing waves with these frequencies are in
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ModeX`.

## ii. Key results

- `PlaneParallelCavity.resonantFrequency` : the resonant frequencies of the cavity.
- `PlaneParallelCavity.resonantFrequency_succ_sub_resonantFrequency` : neighbouring resonant
  frequencies differ by the free spectral range, the speed of light divided by twice the length of
  the cavity.

## iii. Table of contents

- A. The resonant frequencies
- B. The spacing of the resonant frequencies

## iv. References

* Wikipedia contributors, Fabry–Pérot interferometer, section Resonance frequencies and spectral
  line shapes (the resonance frequencies are multiples of the free spectral range).
  <https://en.wikipedia.org/wiki/Fabry%E2%80%93P%C3%A9rot_interferometer#Resonance_frequencies_and_spectral_line_shapes>.
  [ref: wikipedia_fabry_perot_interferometer]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

variable {d : ℕ} (C : PlaneParallelCavity d)

/-!

## A. The resonant frequencies

-/

/-- The `m`-th resonant frequency of the cavity, where `c` is the speed of light. A wave of this
frequency has `m` half wavelengths between the mirrors. -/
noncomputable def resonantFrequency (c : SpeedOfLight) (m : ℕ) : ℝ := m * c / (2 * C.length)

lemma resonantFrequency_def (c : SpeedOfLight) (m : ℕ) :
    C.resonantFrequency c m = m * c / (2 * C.length) := rfl

/-- Every positive longitudinal mode number gives a positive resonant frequency. -/
lemma resonantFrequency_pos (c : SpeedOfLight) {m : ℕ} (hm : m ≠ 0) :
    0 < C.resonantFrequency c m := by
  rw [resonantFrequency_def]
  have := C.length_pos
  have := c.val_pos
  positivity

/-- The `m`-th resonant angular frequency of the cavity is the speed of light `c` times the wave
number of a wave with `m` half wavelengths between the mirrors. This wave number is `m * π` divided
by the length of the cavity. -/
lemma two_pi_mul_resonantFrequency (c : SpeedOfLight) (m : ℕ) :
    2 * Real.pi * C.resonantFrequency c m = m * Real.pi / C.length * c := by
  have := C.length_pos.ne'
  rw [resonantFrequency_def]
  field_simp

/-!

## B. The spacing of the resonant frequencies

-/

/-- Neighbouring resonant frequencies of the cavity differ by the free spectral range, the speed
of light `c` divided by twice the length of the cavity. -/
lemma resonantFrequency_succ_sub_resonantFrequency (c : SpeedOfLight) (m : ℕ) :
    C.resonantFrequency c (m + 1) - C.resonantFrequency c m = c / (2 * C.length) := by
  rw [resonantFrequency_def, resonantFrequency_def]
  push_cast
  ring

end Electromagnetism.PlaneParallelCavity
