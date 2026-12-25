/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationContinuousSpin
/-!

# Equivalent continuous-spin one-particle spaces

## i. Overview

A massless particle of continuous spin has internal states on a circle of radius `μ` in the plane
transverse to its motion. Its one-particle states are built by Wigner's induction
(`Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpin`). Besides the radius, the
construction has an integer label `n`. The lifted rotation by `2 π` about the direction of motion
multiplies every state by `(-1) ^ n`.

Only the parity of the label matters. For a shift of the label by `2 * k`, multiplying each
internal state by `u ^ k` is a unitary equivalence of the internal representations
(`Lorentz.Vector.continuousSpinL2RepresentationEquiv`). Here `u` is the direction on the
internal circle. Applying this internal equivalence at every momentum gives a unitary
equivalence of the one-particle Hilbert spaces
(`Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpinEquiv`).

Labels of different parity give inequivalent one-particle spaces. An equivalence commutes with
the rotation by `2 π`, so it keeps the sign `(-1) ^ n` of a nonzero state
(`Lorentz.ISL2C.neg_one_zpow_eq_of_inducedUnitaryRepresentationContinuousSpin_equiv`). So, for
each radius, the one-particle spaces fall into exactly two classes, as Wigner found. In one the
states are unchanged by a full turn, in the other they change sign.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpinEquiv` : the equivalence of the
  one-particle spaces for labels `n` and `n + 2 * k`.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationContinuousSpinEquiv` : it applies the
  internal equivalence at almost every momentum.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationContinuousSpinEquiv` : it keeps transition
  amplitudes.
- `Lorentz.ISL2C.nonempty_inducedUnitaryRepresentationContinuousSpin_equiv_iff` : the one-particle
  spaces for labels `n` and `m` are equivalent exactly when `m - n` is even.

## iii. Table of contents

- A. The equivalence for an even shift of the label
- B. Unitarity
- C. Classification by the parity of the label

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation, which is built from
  the representation of the little group alone.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5, the list before section 5.1, the single- and double-valued infinite-spin
  representations in four dimensions.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, pp. 184–193, the reduction of the unitary representations of the
  inhomogeneous Lorentz group to representations of the little group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/184>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, p. 198. When the translations of the Euclidean group do not act
  trivially, the massless representations of positive energy are labelled by a positive number.
  It plays the role of the radius `μ` of this module. For each value there is one single-valued
  and one double-valued representation.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/198>.
  [ref: wigner_1939]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (μ : ℝ) (n : ℤ) (ν : Measure Circle)
  [ν.IsMulLeftInvariant] [IsFiniteMeasure ν]

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-!

## A. The equivalence for an even shift of the label

-/

/-- The continuous-spin one-particle spaces with integer labels `n` and `n + 2 * k` are equivalent.
The reference momentum points along the positive z axis and has energy `E`. Here `c` is the speed
of light and `ℏ` is the reduced Planck constant. The internal states live on a circle of radius
`μ`, with a finite rotation-invariant measure `ν`. At each momentum, the equivalence multiplies
the internal state by `u ^ k`, where `u` is the direction on the internal circle. -/
def inducedUnitaryRepresentationContinuousSpinEquiv (k : ℤ) :
    (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν).Equiv
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ (n + 2 * k) ν) :=
  inducedUnitaryRepresentationCongr ℏ (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE)
    (continuousSpinL2RepresentationEquiv c ν hE.ne' μ n k)
    (norm_continuousSpinL2RepresentationEquiv hE.ne' μ n k)
    (continuous_continuousSpinL2Representation_apply hE.ne' μ n)
    (norm_continuousSpinL2Representation hE.ne' μ n)
    (continuous_continuousSpinL2Representation_apply hE.ne' μ (n + 2 * k))
    (norm_continuousSpinL2Representation hE.ne' μ (n + 2 * k)) μ₀

/-- At almost every momentum `p`, the equivalence for a shift of the label by `2 * k` applies the
internal equivalence to the internal state at `p`. That internal equivalence multiplies the
internal state by `u ^ k`, where `u` is the direction on the internal circle. -/
lemma coeFn_inducedUnitaryRepresentationContinuousSpinEquiv (k : ℤ) (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k f =ᵐ[μ₀]
      fun p => continuousSpinL2RepresentationEquiv c ν hE.ne' μ n k (f p) :=
  coeFn_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f

/-- The equivalence for a shift of the label by `2 * k` commutes with every Poincaré
transformation `g`. -/
lemma inducedUnitaryRepresentationContinuousSpinEquiv_inducedUnitaryRepresentationContinuousSpin
    (k : ℤ) (g : ISL2C) (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k
        (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f) =
      inducedUnitaryRepresentationContinuousSpin ℏ c hE μ (n + 2 * k) ν g
        (inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k f) :=
  inducedUnitaryRepresentationCongr_inducedUnitaryRepresentation _ _ _ _ _ _ _ _ _ _ g f

/-!

## B. Unitarity

-/

/-- The equivalence for a shift of the label by `2 * k` keeps the norm of every continuous-spin
state. -/
lemma norm_inducedUnitaryRepresentationContinuousSpinEquiv (k : ℤ) (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    ‖inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f

/-- The equivalence for a shift of the label by `2 * k` keeps the inner product of any two
continuous-spin states. So both labels give the same transition amplitudes. -/
lemma inner_inducedUnitaryRepresentationContinuousSpinEquiv (k : ℤ)
    (f f' : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inner ℂ (inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k f)
      (inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f f'

/-!

## C. Classification by the parity of the label

-/

/-- For a nonzero finite rotation-invariant measure `ν` on the internal circle, the
continuous-spin one-particle spaces with integer labels `n` and `m` are equivalent exactly when
`m - n` is even. For a nonzero radius `μ` the two classes are the single-valued and the
double-valued representation of Wigner, 1939, section 7, part B. -/
lemma nonempty_inducedUnitaryRepresentationContinuousSpin_equiv_iff [NeZero ν] (m : ℤ) :
    Nonempty ((inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν).Equiv
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ m ν)) ↔ Even (m - n) := by
  constructor
  · rintro ⟨e⟩
    have h := neg_one_zpow_eq_of_inducedUnitaryRepresentationContinuousSpin_equiv ℏ c hE μ n ν e
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at h
    rw [Int.even_sub]
    split_ifs at h <;> norm_num at h <;> tauto
  · rintro ⟨k, hk⟩
    rw [show m = n + 2 * k by omega]
    exact ⟨inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k⟩

end Lorentz.ISL2C
