/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Basic
/-!

# Complex numbers away from the components on a momentum orbit

## i. Overview

Fix an orbit of the restricted Lorentz group, such as a mass shell, and a four-vector `a`. Each
four-momentum `k` of the orbit has the real component `⟪k, a⟫ₘ` along `a`. The four-momentum
operator along `a` multiplies a wave function by these components. It has a bounded resolvent at
a complex number `z` when `z` keeps a positive distance from every component `⟪k, a⟫ₘ` on the
orbit. We name this condition `AwayFromOrbitComponents`.

The components are real. So every complex number `z` is at least `|z.im|` away from each of them.
Hence every `z` with nonzero imaginary part satisfies the condition. If `z` satisfies it, so does
its complex conjugate. A restricted Lorentz transformation `Λ` maps the orbit to itself. So the
components along `Λ • a` take the same values as those along `a`, and the condition is kept.

## ii. Key results

- `Lorentz.Vector.AwayFromOrbitComponents` : a complex number keeps a positive distance from
  every component `⟪k, a⟫ₘ` along a four-vector `a` on an orbit.
- `Lorentz.Vector.abs_im_le_norm_minkowskiProduct_sub` : every complex number `z` is at least
  `|z.im|` away from each component `⟪k, a⟫ₘ` on an orbit.
- `Lorentz.Vector.AwayFromOrbitComponents.of_im_ne_zero` : every complex number with nonzero
  imaginary part satisfies the condition.
- `Lorentz.Vector.AwayFromOrbitComponents.conj` : if a complex number satisfies the condition, so
  does its complex conjugate.
- `Lorentz.Vector.AwayFromOrbitComponents.smul` : if a complex number satisfies the condition
  along `a`, it satisfies it along the image of `a` under each restricted Lorentz transformation.

## iii. Table of contents

- A. The condition and its basic properties

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Resolvent formalism, introduction, the resolvent `R(z; A) = (A - zI)⁻¹` of an
  operator `A`.
  <https://en.wikipedia.org/wiki/Resolvent_formalism> [ref: wikipedia_resolvent_formalism]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open LorentzGroup

variable {d : ℕ}

/-!

## A. The condition and its basic properties

-/

/-- The complex number `z` keeps a positive distance from the component `⟪k, a⟫ₘ` along the
four-vector `a` of every four-momentum `k` of the orbit of `q`. At such a `z`, the four-momentum
operator along `a` has a resolvent. -/
def AwayFromOrbitComponents (q a : Vector d) (z : ℂ) : Prop :=
  ∃ δ > 0, ∀ k : MulAction.orbit (restricted d) q, δ ≤ ‖(⟪(k : Vector d), a⟫ₘ : ℂ) - z‖

/-- If the complex number `z` keeps a distance at least `δ > 0` from the component `⟪k, a⟫ₘ` along
the four-vector `a` of every four-momentum `k` of the orbit, it is away from these components. -/
lemma AwayFromOrbitComponents.of_le {q a : Vector d} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k : MulAction.orbit (restricted d) q, δ ≤ ‖(⟪(k : Vector d), a⟫ₘ : ℂ) - z‖) :
    AwayFromOrbitComponents q a z :=
  ⟨δ, hδ, h⟩

/-- Every complex number `z` is at distance at least `|z.im|` from the real component `⟪k, a⟫ₘ`
along the four-vector `a` of each four-momentum `k` of the orbit. -/
lemma abs_im_le_norm_minkowskiProduct_sub {q : Vector d} (a : Vector d) (z : ℂ)
    (k : MulAction.orbit (restricted d) q) :
    |z.im| ≤ ‖(⟪(k : Vector d), a⟫ₘ : ℂ) - z‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]

/-- Every complex number with nonzero imaginary part is away from the components along the
four-vector `a` on an orbit. -/
lemma AwayFromOrbitComponents.of_im_ne_zero {q : Vector d} (a : Vector d) {z : ℂ}
    (hz : z.im ≠ 0) : AwayFromOrbitComponents q a z :=
  .of_le (abs_pos.2 hz) (abs_im_le_norm_minkowskiProduct_sub a z)

/-- If a complex number is away from the components along the four-vector `a` on an orbit, so is
its complex conjugate. -/
lemma AwayFromOrbitComponents.conj {q a : Vector d} {z : ℂ}
    (hz : AwayFromOrbitComponents q a z) : AwayFromOrbitComponents q a (starRingEnd ℂ z) := by
  obtain ⟨δ, hδ, h⟩ := hz
  refine .of_le hδ fun k => ?_
  rw [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]
  exact h k

/-- If a complex number is away from the components along the four-vector `a` on an orbit, it is
away from the components along `Λ • a`, for each restricted Lorentz transformation `Λ`. -/
lemma AwayFromOrbitComponents.smul {q a : Vector d} {z : ℂ} {Λ : LorentzGroup d}
    (hΛ : Λ ∈ restricted d) (hz : AwayFromOrbitComponents q a z) :
    AwayFromOrbitComponents q (Λ • a) z := by
  obtain ⟨δ, hδ, h⟩ := hz
  refine .of_le hδ fun k => ?_
  have hk := h ((⟨Λ, hΛ⟩ : restricted d)⁻¹ • k)
  rwa [MulAction.orbit.coe_smul, Subgroup.smul_def, Subgroup.coe_inv,
    ← minkowskiProduct_invariant _ _ Λ, smul_inv_smul] at hk

end Vector

end Lorentz
