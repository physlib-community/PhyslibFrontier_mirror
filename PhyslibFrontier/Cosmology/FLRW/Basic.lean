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

* None.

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
