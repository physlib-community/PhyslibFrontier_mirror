/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Gauge singlets

## i. Overview

Fermions that carry no charge under a gauge algebra are gauge singlets. Every gauge generator acts
on them by the zero matrix. Physicists write `n` such fermions as `1^⊕n`, or `(1, 1)` for one
fermion neutral under both factors of `su(3) ⊕ su(2)`, such as the positron. Gauge singlets do
not run in any triangle diagram, so they are anomaly free.

## ii. Key results

- `FermionRepresentation.trivial` : a gauge algebra acting trivially on `n` fermions.
- `FermionRepresentation.isAnomalyFree_trivial` : gauge singlets are anomaly free.

## iii. Table of contents

- A. Gauge singlets

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the fermions include three Standard Model singlets,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] (n : ℕ)

/-!

## A. Gauge singlets

-/

/-- The gauge algebra `L` acting on `n` gauge-singlet Weyl fermions: every generator acts by the
  zero matrix. -/
noncomputable def trivial : FermionRepresentation L n where
  toLieHom := 0

/-- On gauge singlets, every generator acts by the zero matrix. -/
@[simp]
lemma representationMatrix_trivial (a : L) : (trivial L n).representationMatrix a = 0 := rfl

/-- Gauge singlets have no cubic anomaly. -/
@[simp]
lemma cubicAnomaly_trivial (a b c : L) : (trivial L n).cubicAnomaly a b c = 0 := by
  simp [cubicAnomaly]

/-- Gauge singlets are anomaly free. -/
lemma isAnomalyFree_trivial : (trivial L n).IsAnomalyFree := cubicAnomaly_trivial L n

end FermionRepresentation
