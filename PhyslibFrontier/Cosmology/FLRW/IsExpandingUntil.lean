/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Basic
/-!

# Universes that have expanded up to the present

## i. Overview

Observations of distant sources only probe the past of the universe. The relation between redshift,
time and distance therefore needs the universe to have expanded in the past, and nothing about its
future. This file defines that condition, that the scale factor has grown at every time up to the
present time `t₀`.

A closed universe observed before it starts to contract satisfies the condition.

## ii. Key results

- `FLRW.IsExpandingUntil` : the universe has expanded at every time up to the present.
- `FLRW.IsExpandingUntil.hubbleConstant_pos` : the Hubble parameter of the past is positive.

## iii. Table of contents

- A. Expansion up to the present

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 2, equation (1) (the Hubble constant
  of an expanding universe), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S2.E1.
  [ref: Hogg1999]
* S. M. Carroll, Lecture Notes on General Relativity, chapter 8, Cosmology, equation (8.37) (the
  Hubble parameter as the rate of expansion).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll8.html#:~:text=The%20rate%20of%20expansion%20is%20characterized%20by>.
  [ref: Carroll1997]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time FriedmannEquation

/-!

## A. Expansion up to the present

-/

/-- The universe has expanded up to the present time `t₀`. Its scale factor grows at every time
  of the model up to and including `t₀`. -/
def IsExpandingUntil (U : FLRW) (t₀ : PresentTime U) : Prop :=
  ∀ t ∈ U.I, t ≤ t₀ → 0 < ∂ₜ U.a t

/-- In a universe that has expanded up to the present, the Hubble parameter is positive at every
  past time. -/
lemma IsExpandingUntil.hubbleConstant_pos {U : FLRW} {t₀ : PresentTime U}
    (hexp : U.IsExpandingUntil t₀) {t : Time} (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    0 < hubbleConstant U.a t :=
  div_pos (hexp t ht htt₀) (U.a_pos t ht)

end Cosmology.FLRW
