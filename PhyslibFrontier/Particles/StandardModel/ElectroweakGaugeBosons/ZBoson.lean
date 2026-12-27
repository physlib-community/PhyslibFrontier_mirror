/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PhyslibFrontier.Particles.StandardModel.ElectroweakCouplings.Basic
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.Basic
/-!

# The Z boson

## i. Overview

The weak isospin boson `W^3_μ` and the hypercharge boson `B_μ` mix. With the weak isospin
coupling `g` and the hypercharge coupling `g'`, the `Z` boson is the combination
`Z_μ = (g W^3_μ - g' B_μ) / √(g² + g'²)`. This is `ElectroweakGaugeBosons.zBoson`. It is a real
vector field, and it is the neutral field that gets a mass once the Higgs vacuum breaks the
symmetry. The factor `1 / √(g² + g'²)` normalizes it. The coefficients of `W^3_μ` and `B_μ` in
`Z_μ` are then the cosine and minus the sine of an angle, the weak mixing angle.

The Higgs vacuum couples to the neutral gauge bosons `W^3_μ` and `B_μ` only through the
combination `g W^3_μ - g' B_μ`. The square of this combination is `(g² + g'²) Z_μ²`. This holds
also for `g = g' = 0`, where both sides vanish.

Lean labels the weak isospin bosons from `0`. The field `W^3` is `G.weakIsospinBoson 2`, and
the field `B` is `G.hyperchargeBoson`. The couplings `g` and `g'` are `c.weakIsospinCoupling`
and `c.hyperchargeCoupling`. The field `Z` is `G.zBoson c`.

## ii. Key results

- `ElectroweakGaugeBosons.zBoson` : the `Z` boson `Z_μ`.
- `ElectroweakGaugeBosons.weakIsospinCoupling_sq_add_hyperchargeCoupling_sq_mul_zBoson_sq` :
  the square of `g W^3_μ - g' B_μ` is `(g² + g'²) Z_μ²`.
- `ElectroweakGaugeBosons.zBoson_eq_zero_iff` : when `g` and `g'` are not both zero, `Z_μ = 0`
  exactly when `g W^3_μ = g' B_μ`.

## iii. Table of contents

- A. The Z boson

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the field `Z^0_μ = (g A^3_μ - g' B_μ) / √(g² + g'²)`, with the weak
  isospin bosons written `A^a_μ`). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the field `Z_μ = (g_2 W^3_μ - g_1 B_μ) / √(g_2² + g_1²)`, with the
  couplings written `g_2` and `g_1`),
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>. [ref: djouadi2008_anatomy]
* S. L. Glashow, Partial Symmetries of Weak Interactions, Nucl. Phys. 22 (1961), 579–588,
  Section 3, pp. 582–584 (the `SU(2) × U(1)` gauge bosons and the mixing of the two neutral
  bosons into the photon and a neutral intermediate vector boson).
  <https://doi.org/10.1016/0029-5582(61)90469-2>. [ref: glashow_1961]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.E (the neutral
  gauge bosons mix into a massive `Z` boson and a massless photon, credited to Weinberg and Salam),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS5>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace ElectroweakGaugeBosons

/-!

## A. The Z boson

-/

/-- The `Z` boson. It is the third weak isospin boson times the weak isospin coupling, minus the
  hypercharge boson times the hypercharge coupling, divided by the square root of the sum of
  the squares of the two couplings. This is the neutral massive boson of the electroweak theory
  of Weinberg and Salam. -/
def zBoson (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) :
    SpaceTime → Fin 1 ⊕ Fin 3 → ℝ := fun x μ =>
  (c.weakIsospinCoupling * G.weakIsospinBoson 2 x μ -
    c.hyperchargeCoupling * G.hyperchargeBoson x μ) /
    √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2)

variable (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) (x : SpaceTime)
  (μ : Fin 1 ⊕ Fin 3)

/-- At each spacetime point and Lorentz index, the `Z` boson is the normalized combination of
  the third weak isospin boson and the hypercharge boson, weighted by their gauge couplings. -/
lemma zBoson_apply : G.zBoson c x μ =
    (c.weakIsospinCoupling * G.weakIsospinBoson 2 x μ -
      c.hyperchargeCoupling * G.hyperchargeBoson x μ) /
      √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) := rfl

/-- The square of the `Z` boson, times the sum of the squares of the two gauge couplings, is the
  square of the combination of the third weak isospin boson and the hypercharge boson that
  couples to the Higgs vacuum. -/
lemma weakIsospinCoupling_sq_add_hyperchargeCoupling_sq_mul_zBoson_sq :
    (c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) * G.zBoson c x μ ^ 2 =
      (c.weakIsospinCoupling * G.weakIsospinBoson 2 x μ -
        c.hyperchargeCoupling * G.hyperchargeBoson x μ) ^ 2 := by
  rw [zBoson_apply, div_pow, Real.sq_sqrt (by positivity)]
  rcases eq_or_ne (c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) 0 with h | h
  · have hc : c.weakIsospinCoupling = 0 := by nlinarith [sq_nonneg c.hyperchargeCoupling]
    have hc' : c.hyperchargeCoupling = 0 := by nlinarith [sq_nonneg c.weakIsospinCoupling]
    simp [hc, hc']
  · field_simp

/-- When the two gauge couplings are not both zero, the `Z` boson vanishes exactly when the
  third weak isospin boson and the hypercharge boson, each times its own gauge coupling, are
  equal. -/
lemma zBoson_eq_zero_iff {c : ElectroweakCouplings}
    (hc : c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2 ≠ 0) :
    G.zBoson c x μ = 0 ↔ c.weakIsospinCoupling * G.weakIsospinBoson 2 x μ =
      c.hyperchargeCoupling * G.hyperchargeBoson x μ := by
  rw [zBoson_apply, div_eq_zero_iff,
    or_iff_left ((Real.sqrt_ne_zero (by positivity)).mpr hc), sub_eq_zero]

end ElectroweakGaugeBosons

end StandardModel
