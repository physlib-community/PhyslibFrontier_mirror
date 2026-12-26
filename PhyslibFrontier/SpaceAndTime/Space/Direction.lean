/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Module
/-!

# Directions in space

## i. Overview

Physlib describes a direction in space, such as the direction of travel of a wave, by a unit
vector. In this module we show that the unit vector determines the direction.

## ii. Key results

- `Space.Direction.ext` : directions with the same unit vector are equal.

## iii. Table of contents

- A. Equality of directions

## iv. References

* Wikipedia contributors, Unit vector, introduction (a unit vector has length one, and the
  normalized vector of a nonzero vector is the unit vector in its direction).
  <https://en.wikipedia.org/wiki/Unit_vector>. [ref: wikipedia_unit_vector]

-/

@[expose] public section

namespace Space

/-!

## A. Equality of directions

-/

/-- Two directions with the same unit vector are equal. -/
@[ext]
lemma Direction.ext {d : ℕ} {s s' : Direction d} (h : s.unit = s'.unit) : s = s' := by
  cases s
  cases h
  rfl

end Space
