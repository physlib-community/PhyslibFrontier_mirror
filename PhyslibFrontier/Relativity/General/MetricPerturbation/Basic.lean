/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.Derivatives
/-!

# Metric perturbations of Minkowski space

## i. Overview

A weak gravitational field is a small deviation of the metric of spacetime from the Minkowski
metric. In inertial coordinates the metric is `g_μν = η_μν + h_μν`. The metric perturbation `h_μν`
is a symmetric tensor field on Minkowski space. General relativity linearized about Minkowski space
keeps only the terms of first order in `h_μν`. It describes, for example, gravitational waves far
from their source, and Newtonian gravity.

Being small is not part of the definition of a metric perturbation. The linearized theory is linear
in `h_μν`, so its equations make sense for a perturbation of any size.

The Minkowski metric is Physlib's `minkowskiMatrix`, of signature `(+, -, ..., -)`. Carroll uses
the opposite signature. Changing the signature changes the sign of `g_μν`, and so also that of
`h_μν`.

## ii. Key results

- `MetricPerturbation` : a symmetric tensor field `h_μν` on Minkowski space.
- `MetricPerturbation.metric` : the perturbed metric `g_μν = η_μν + h_μν`.
- `MetricPerturbation.contDiff_component` : the components of a `C^n` perturbation are `C^n`.

## iii. Table of contents

- A. Metric perturbations
- B. Addition of metric perturbations
- C. The perturbed metric
- D. Derivatives of the components

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.1).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]
* Wikipedia, Linearized gravity, section Weak-field approximation.
  <https://en.wikipedia.org/wiki/Linearized_gravity#Weak-field_approximation>.
  [ref: wikipedia_linearized_gravity]
* A. Einstein, Näherungsweise Integration der Feldgleichungen der Gravitation, Sitzungsber. Preuss.
  Akad. Wiss. (1916), pp. 688–696, cited as a whole (the first calculation of gravitational
  radiation in general relativity, according to Flanagan and Hughes below).
  <https://archive.org/details/sitzungsberichte1916deutsch/page/688>. [ref: einstein_1916]
* A. Einstein, Über Gravitationswellen, Sitzungsber. Preuss. Akad. Wiss. (1918), pp. 154–167, cited
  as a whole (the energy carried by gravitational waves, found from a linearized version of the
  field equations, according to Kennefick below).
  <https://archive.org/details/mobot31753002089727/page/154>. [ref: einstein_1918]
* D. Kennefick, Controversies in the History of the Radiation Reaction problem in General
  Relativity, Section 3 (Einstein's papers of 1916 and 1918, and his use of a linearized version of
  his field equations). <https://ar5iv.labs.arxiv.org/html/gr-qc/9704002#S3>.
  [ref: kennefick_1997]
* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, New J. Phys. 7 (2005)
  204, Section 1 (the credit to Einstein for the first calculation of gravitational radiation),
  <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S1>, and Section 2, equation (2.1) (the perturbed
  metric `g_μν = η_μν + h_μν`), <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S2>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime

open scoped minkowskiMatrix

namespace GeneralRelativity

/-!

## A. Metric perturbations

-/

/-- A perturbation `h_μν` of the Minkowski metric in `1 + d` spacetime dimensions. It is a symmetric
tensor field on spacetime, given by its components with lower indices in inertial coordinates.
The perturbed metric `g_μν = η_μν + h_μν` is equation (6.1) of Carroll. -/
structure MetricPerturbation (d : ℕ := 3) where
  /-- The components `h_μν` of the perturbation at each event. -/
  val : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ
  /-- The perturbation is symmetric. -/
  symm' (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) : val x μ ν = val x ν μ

namespace MetricPerturbation

variable {d : ℕ}

instance : CoeFun (MetricPerturbation d)
    (fun _ => SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) where
  coe := val

/-- Two metric perturbations with the same components at every event are equal. -/
@[ext]
lemma eq_of_apply_eq {h k : MetricPerturbation d} (hk : ∀ x μ ν, h x μ ν = k x μ ν) : h = k := by
  cases h
  cases k
  congr
  funext x μ ν
  exact hk x μ ν

/-- The components of a metric perturbation are symmetric, `h_μν = h_νμ`. -/
lemma symm (h : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h x μ ν = h x ν μ :=
  h.symm' x μ ν

/-!

## B. Addition of metric perturbations

The linearized theory obeys the superposition principle, so weak gravitational fields are added
component by component.

-/

instance : Zero (MetricPerturbation d) where
  zero := ⟨fun _ _ _ => 0, fun _ _ _ => rfl⟩

instance : Add (MetricPerturbation d) where
  add h k := ⟨fun x μ ν => h x μ ν + k x μ ν, fun x μ ν => by rw [h.symm, k.symm]⟩

/-- The zero perturbation, for which spacetime is Minkowski space, has zero components. -/
@[simp]
lemma zero_apply (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (0 : MetricPerturbation d) x μ ν = 0 := rfl

/-- The components of the superposition of two metric perturbations are the sums of their
components. -/
@[simp]
lemma add_apply (h k : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (h + k) x μ ν = h x μ ν + k x μ ν := rfl

instance : AddCommMonoid (MetricPerturbation d) where
  add_assoc h k l := by ext; simp [add_assoc]
  zero_add h := by ext; simp
  add_zero h := by ext; simp
  add_comm h k := by ext; simp [add_comm]
  nsmul := nsmulRec

/-!

## C. The perturbed metric

-/

/-- The perturbed metric `g_μν = η_μν + h_μν` of spacetime at an event. -/
noncomputable def metric (h : MetricPerturbation d) (x : SpaceTime d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  η + Matrix.of (h x)

/-- The components of the perturbed metric are `η_μν + h_μν`. -/
lemma metric_apply (h : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h.metric x μ ν = η μ ν + h x μ ν := rfl

/-- Without a perturbation the metric of spacetime is the Minkowski metric. -/
@[simp]
lemma metric_zero (x : SpaceTime d) : (0 : MetricPerturbation d).metric x = η := by
  ext μ ν
  simp [metric_apply]

/-- The perturbed metric is symmetric. -/
lemma metric_isSymm (h : MetricPerturbation d) (x : SpaceTime d) : (h.metric x).IsSymm := by
  refine Matrix.IsSymm.ext fun μ ν => ?_
  rw [metric_apply, metric_apply, h.symm x ν μ, ← Matrix.transpose_apply η,
    minkowskiMatrix.eq_transpose]

/-!

## D. Derivatives of the components

-/

/-- Each component `h_μν` of a `C^n` metric perturbation is a `C^n` function on spacetime. -/
@[fun_prop]
lemma contDiff_component {h : MetricPerturbation d} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h.val)
    (μ ν : Fin 1 ⊕ Fin d) : ContDiff ℝ n (fun x => h x μ ν) :=
  contDiff_pi.mp (contDiff_pi.mp hh μ) ν

/-- The second derivatives `∂_μ ∂_ν h_ρσ` of the superposition of two twice continuously
differentiable metric perturbations are the sums of their second derivatives. -/
lemma deriv_deriv_add {h k : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (hk : ContDiff ℝ 2 k.val) (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    ∂_ μ (∂_ ν (fun y => (h + k) y ρ σ)) x =
      ∂_ μ (∂_ ν (fun y => h y ρ σ)) x + ∂_ μ (∂_ ν (fun y => k y ρ σ)) x := by
  have hh' := contDiff_component hh ρ σ
  have hk' := contDiff_component hk ρ σ
  simp only [add_apply]
  rw [fun_deriv_add ν _ _ (hh'.differentiable two_ne_zero)
    (hk'.differentiable two_ne_zero), fun_deriv_add μ _ _
    (differentiable_deriv ν _ hh') (differentiable_deriv ν _ hk')]

end MetricPerturbation

end GeneralRelativity
