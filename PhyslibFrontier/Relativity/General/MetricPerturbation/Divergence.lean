/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.Basic
/-!

# Divergence of a metric perturbation

## i. Overview

The Minkowski metric raises the derivative index in the divergence. Its diagonal form
reduces the contraction to a single sum over spacetime coordinates.

## ii. Key results

- `MetricPerturbation.divergence` : divergence of a metric perturbation.

## iii. Table of contents

- A. Divergence of a metric perturbation

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2,
  contracted derivative in (2.10).
  <https://arxiv.org/pdf/gr-qc/0501041#page=6>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

namespace GeneralRelativity.MetricPerturbation

open SpaceTime
open scoped minkowskiMatrix

variable {d : ℕ}

/-!

## A. Divergence of a metric perturbation

-/

/-- The divergence contracts the first index of the perturbation with a raised derivative. -/
noncomputable def divergence (h : MetricPerturbation d) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ μ, η μ μ * ∂_ μ (fun y => h y μ ν) x

lemma divergence_apply (h : MetricPerturbation d) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    h.divergence x ν = ∑ μ, η μ μ * ∂_ μ (fun y => h y μ ν) x := rfl

end GeneralRelativity.MetricPerturbation
