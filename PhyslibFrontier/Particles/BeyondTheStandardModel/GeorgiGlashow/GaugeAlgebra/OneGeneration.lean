/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.AntisymmetricSquare
public import PhyslibFrontier.QFT.FermionRepresentation.Conjugate
/-!

# The Georgi–Glashow gauge algebra acting on one generation of fermions

## i. Overview

In the Georgi–Glashow model the gauge algebra `su(5)` acts on the `15` left-handed Weyl fermions of
one generation in the `5̄ ⊕ 10`. The `5̄` is the conjugate of the defining representation, and the
`10` is its antisymmetric square.

The cubic anomaly of the `10` is that of the `5`, which cancels against that of the `5̄`. So the
model is anomaly free. The action is also faithful, so `su(5)` is a subalgebra of `su(15)`.

## ii. Key results

- `GeorgiGlashow.oneGeneration` : `su(5)` acting on one generation of fermions.
- `GeorgiGlashow.isAnomalyFree_oneGeneration` : the action is anomaly free.
- `GeorgiGlashow.injective_toLieHom_oneGeneration` : the action is faithful.

## iii. Table of contents

- A. The action of the gauge algebra

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the gauge group `SU(5)`),
  https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (the fermions of
  one generation in representations of `SU(5)`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `su(5)` is a subalgebra of `su(15)` when there is no singlet neutrino,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace GeorgiGlashow

open FermionRepresentation

/-!

## A. The action of the gauge algebra

-/

/-- The Georgi–Glashow gauge algebra `su(5)` acting on one generation of fermions, in the
  `5̄ ⊕ 10`. The `5̄` is the conjugate of the defining representation, and the `10` is its
  antisymmetric square. -/
noncomputable def oneGeneration : FermionRepresentation GaugeAlgebra (5 + Nat.choose 5 2) :=
  (defining 5).conjugate.directSum (defining 5).antisymmetricSquare

/-- A generator `a` acts on one generation by the block-diagonal matrix whose blocks are its
  matrices in the `5̄` and in the `10`. -/
lemma representationMatrix_oneGeneration (a : GaugeAlgebra) :
    oneGeneration.representationMatrix a = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((defining 5).conjugate.representationMatrix a) 0 0
        ((defining 5).antisymmetricSquare.representationMatrix a)) := rfl

/-- The Georgi–Glashow gauge algebra acts on one generation of fermions without anomalies, since
  the anomalies of the `5̄` and the `10` cancel. -/
lemma isAnomalyFree_oneGeneration : oneGeneration.IsAnomalyFree := fun a b c => by
  rw [oneGeneration, cubicAnomaly_directSum, cubicAnomaly_conjugate,
    cubicAnomaly_antisymmetricSquare]
  push_cast
  ring

/-- Different generators of `su(5)` act differently on one generation of fermions. -/
lemma injective_toLieHom_oneGeneration : Function.Injective oneGeneration.toLieHom :=
  injective_toLieHom_directSum_left _
    (injective_toLieHom_conjugate (R := defining 5) fun _ _ h => h)

end GeorgiGlashow
