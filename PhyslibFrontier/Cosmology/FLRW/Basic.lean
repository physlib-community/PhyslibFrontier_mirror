/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Basic
/-!

# Basic properties of FLRW models

## i. Overview

An FLRW model describes a universe during an open interval of cosmic time. A Big Bang is not itself
a time of the model, so the model has no first instant. An observer at the present time can
therefore always receive light from the past.

## ii. Key results

- `FLRW.exists_lt_mem_I` : every time of the model, such as the present, has a past.

## iii. Table of contents

- A. The times of the model

## iv. References

* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 12, the section on
  Robertson–Walker spacetimes (cosmic time runs over an open interval `I`, and the Big Bang is the
  initial endpoint of `I`, not a time of the model). [ref: oneill1983semi]
* D. W. Hogg, Distance measures in cosmology, section 10 (the lookback time, the difference between
  the age of the universe at observation and its age when the light was emitted),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S10. [ref: Hogg1999]
* S. M. Carroll, Lecture Notes on General Relativity, chapter 8, Cosmology, the paragraph on
  the Big Bang after Figure 8.1, between equations (8.41) and (8.42) (the singularity at which the
  scale factor vanishes, from which the universe starts).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll8.html#:~:text=represents%20the%20creation%20of%20the%20universe%20from%20a%20singular%20state>.
  [ref: Carroll1997]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set
open scoped Topology

/-!

## A. The times of the model

-/

/-- Every time of the model, such as the present, has a past. -/
lemma exists_lt_mem_I (U : FLRW) {t : Time} (ht : t ∈ U.I) : ∃ s ∈ U.I, s < t := by
  have hev : ∀ᶠ τ in 𝓝 t.val, (⟨τ⟩ : Time) ∈ U.I :=
    toRealCLE.symm.continuous.continuousAt.eventually (U.isOpen_I.mem_nhds ht)
  obtain ⟨τ, hτ, hlt⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio t.val))).exists
  exact ⟨⟨τ⟩, hτ, (Time.lt_def _ _).mpr hlt⟩

end Cosmology.FLRW
