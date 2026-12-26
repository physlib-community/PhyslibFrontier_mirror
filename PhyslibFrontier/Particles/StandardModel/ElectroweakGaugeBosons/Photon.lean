/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.ZBoson
/-!

# The photon

## i. Overview

The weak isospin boson `W^3_μ` and the hypercharge boson `B_μ` mix. With the weak isospin
coupling `g` and the hypercharge coupling `g'`, the photon is the combination
`A_μ = (g' W^3_μ + g B_μ) / √(g² + g'²)`. This is `ElectroweakGaugeBosons.photon`. It is a real
vector field. The `Z` boson is `Z_μ = (g W^3_μ - g' B_μ) / √(g² + g'²)`.

The photon is the combination of `W^3_μ` and `B_μ` orthogonal to the `Z` boson. When `g` and
`g'` are not both zero, the fields `Z_μ` and `A_μ` are a rotation of `W^3_μ` and `B_μ`, by the
weak mixing angle. The inverse rotation is `W^3_μ = (g Z_μ + g' A_μ) / √(g² + g'²)` and
`B_μ = (g A_μ - g' Z_μ) / √(g² + g'²)`. A rotation keeps the sum of squares, so
`Z_μ² + A_μ² = (W^3_μ)² + B_μ²`. So `Z_μ` and `A_μ` are normalized as `W^3_μ` and `B_μ` are.

The Higgs vacuum couples to `W^3_μ` and `B_μ` only through the combination `g W^3_μ - g' B_μ`,
which is `√(g² + g'²) Z_μ`. The photon does not couple to the vacuum, and it stays massless.

Lean labels the weak isospin bosons from `0`. The field `W^3` is `G.weakIsospinBoson 2`, and
the field `B` is `G.hyperchargeBoson`. The couplings `g` and `g'` are `c.weakIsospinCoupling`
and `c.hyperchargeCoupling`. The fields `A` and `Z` are `G.photon c` and `G.zBoson c`.

## ii. Key results

- `ElectroweakGaugeBosons.photon` : the photon `A_μ`.
- `ElectroweakGaugeBosons.weakIsospinBoson_two_eq_zBoson_add_photon` : the field `W^3_μ` from
  the `Z` boson and the photon.
- `ElectroweakGaugeBosons.hyperchargeBoson_eq_photon_sub_zBoson` : the field `B_μ` from the
  `Z` boson and the photon.
- `ElectroweakGaugeBosons.zBoson_sq_add_photon_sq` : `Z_μ² + A_μ² = (W^3_μ)² + B_μ²`.

## iii. Table of contents

- A. The photon
- B. The rotation of the neutral gauge bosons

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the field `A_μ = (g' A^3_μ + g B_μ) / √(g² + g'²)`, orthogonal to
  `Z^0_μ`, and the rotation by the weak mixing angle, with the weak isospin bosons written
  `A^a_μ`). [ref: peskin_schroeder_qft]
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

## A. The photon

-/

/-- The photon. It is the third weak isospin boson times the hypercharge coupling, plus the
  hypercharge boson times the weak isospin coupling, divided by the square root of the sum of
  the squares of the two couplings. This is the massless boson of the electroweak theory of
  Weinberg and Salam. -/
def photon (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) :
    SpaceTime → Fin 1 ⊕ Fin 3 → ℝ := fun x μ =>
  (c.hyperchargeCoupling * G.weakIsospinBoson 2 x μ +
    c.weakIsospinCoupling * G.hyperchargeBoson x μ) /
    √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2)

variable (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) (x : SpaceTime)
  (μ : Fin 1 ⊕ Fin 3)

/-- At each spacetime point and Lorentz index, the photon is the normalized combination of the
  third weak isospin boson and the hypercharge boson, each weighted by the gauge coupling of the
  other. -/
lemma photon_apply : G.photon c x μ =
    (c.hyperchargeCoupling * G.weakIsospinBoson 2 x μ +
      c.weakIsospinCoupling * G.hyperchargeBoson x μ) /
      √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) := rfl

/-!

## B. The rotation of the neutral gauge bosons

The lemmas of this section assume that `g` and `g'` are not both zero, as the hypothesis
`g² + g'² ≠ 0`. The fields `Z_μ` and `A_μ` are then a rotation of `W^3_μ` and `B_μ`.

-/

variable {c}

/-- When the two gauge couplings are not both zero, the third weak isospin boson is the
  normalized combination of the `Z` boson and the photon, weighted by the weak isospin coupling
  and the hypercharge coupling. -/
lemma weakIsospinBoson_two_eq_zBoson_add_photon
    (hc : c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2 ≠ 0) :
    G.weakIsospinBoson 2 x μ =
      (c.weakIsospinCoupling * G.zBoson c x μ + c.hyperchargeCoupling * G.photon c x μ) /
        √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) := by
  have hs : √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) ≠ 0 :=
    (Real.sqrt_ne_zero (by positivity)).mpr hc
  rw [zBoson_apply, photon_apply]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- When the two gauge couplings are not both zero, the hypercharge boson is the normalized
  combination of the photon and the `Z` boson, weighted by the weak isospin coupling and minus
  the hypercharge coupling. -/
lemma hyperchargeBoson_eq_photon_sub_zBoson
    (hc : c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2 ≠ 0) :
    G.hyperchargeBoson x μ =
      (c.weakIsospinCoupling * G.photon c x μ - c.hyperchargeCoupling * G.zBoson c x μ) /
        √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) := by
  have hs : √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) ≠ 0 :=
    (Real.sqrt_ne_zero (by positivity)).mpr hc
  rw [zBoson_apply, photon_apply]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- When the two gauge couplings are not both zero, the squares of the `Z` boson and the photon
  add up to the squares of the third weak isospin boson and the hypercharge boson. -/
lemma zBoson_sq_add_photon_sq
    (hc : c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2 ≠ 0) :
    G.zBoson c x μ ^ 2 + G.photon c x μ ^ 2 =
      G.weakIsospinBoson 2 x μ ^ 2 + G.hyperchargeBoson x μ ^ 2 := by
  rw [zBoson_apply, photon_apply, div_pow, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end ElectroweakGaugeBosons

end StandardModel
