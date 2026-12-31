/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.HarmonicGauge
/-!

# Transverse traceless metric perturbations

## i. Overview

Choose the third spatial axis as the direction of propagation. In transverse traceless
coordinates for a plane wave, the time and longitudinal components vanish. The remaining
symmetric two by two block has zero trace, leaving two independent fields. The plus
polarization stretches one transverse axis while contracting the other. The cross
polarization has its axes rotated by forty-five degrees.

Here transversality is algebraic, relative to the chosen axis. We separate this condition
from the differential gauge condition and the vacuum field equation. In particular we
allow arbitrary spacetime dependence before imposing the plane symmetry of the profiles.

## ii. Key results

- `TransverseTraceless.diagonal` : the transverse diagonal components are opposite.
- `TransverseTraceless.divergence_eq` : only transverse derivatives enter the divergence.
- `TransverseTraceless.linearizedRiemannTensor_time` : tidal curvature in terms of the field.

## iii. Table of contents

- A. Transverse traceless perturbations
- B. Tidal curvature

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2.1,
  transverse traceless gauge, and Section 3, tidal effects of the two polarizations.
  <https://arxiv.org/pdf/gr-qc/0501041#page=8> and <https://arxiv.org/pdf/gr-qc/0501041#page=16>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime Sum
open scoped minkowskiMatrix

namespace GeneralRelativity.MetricPerturbation

/-!

## A. Transverse traceless perturbations

-/

/-- A purely spatial, trace-free perturbation transverse to the third spatial axis. -/
structure TransverseTraceless (h : MetricPerturbation 3) : Prop where
  /-- All components with a time index vanish. -/
  temporal (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) : h x (inl 0) ν = 0
  /-- All components along the third spatial axis vanish. -/
  longitudinal (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) : h x (inr 2) ν = 0
  /-- The Minkowski trace vanishes. -/
  trace_eq_zero : h.trace = 0

variable {h : MetricPerturbation 3}

/-- Trace reversal leaves a transverse traceless perturbation unchanged. -/
lemma TransverseTraceless.traceReverse_eq (ht : h.TransverseTraceless) : h.traceReverse = h := by
  ext x μ ν
  simp [traceReverse_apply, ht.trace_eq_zero]

/-- The two transverse diagonal components of a transverse traceless perturbation are opposite. -/
lemma TransverseTraceless.diagonal (ht : h.TransverseTraceless) (x : SpaceTime 3) :
    h x (inr 1) (inr 1) = -h x (inr 0) (inr 0) := by
  have hx := congrFun ht.trace_eq_zero x
  simp [trace_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_three, ht.temporal,
    ht.longitudinal] at hx
  linarith

/-- The divergence of a transverse traceless perturbation involves only transverse derivatives. -/
lemma TransverseTraceless.divergence_eq (ht : h.TransverseTraceless) (x : SpaceTime 3)
    (ν : Fin 1 ⊕ Fin 3) :
    h.divergence x ν = -∂_ (inr 0) (fun y => h y (inr 0) ν) x -
      ∂_ (inr 1) (fun y => h y (inr 1) ν) x := by
  simp [divergence_apply, Fintype.sum_sum_type, Fin.sum_univ_three, ht.temporal,
    ht.longitudinal, sub_eq_add_neg]
  exact add_comm _ _

/-!

## B. Tidal curvature

The coordinate with time index is `ct`, so the two time derivatives below are with
respect to `ct` rather than `t`. The polarization fields themselves need not be gauge
invariant. Their second time derivatives can be read off from the curvature.

-/

/-- The tidal curvature of a transverse traceless perturbation is minus half its second
coordinate time derivative. -/
lemma TransverseTraceless.linearizedRiemannTensor_time (ht : h.TransverseTraceless)
    (x : SpaceTime 3) (i j : Fin 3) :
    h.linearizedRiemannTensor x (inl 0) (inr i) (inl 0) (inr j) =
      -(1 / 2) * ∂_ (inl 0) (∂_ (inl 0) (fun y => h y (inr i) (inr j))) x := by
  have hz (y) := (h.symm y (inr i) (inl 0)).trans (ht.temporal y (inr i))
  simp [linearizedRiemannTensor, ht.temporal, hz, SpaceTime.deriv_eq]

end GeneralRelativity.MetricPerturbation
