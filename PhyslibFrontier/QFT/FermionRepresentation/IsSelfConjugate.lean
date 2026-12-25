/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.Conjugate
/-!

# Self-conjugate representations on Weyl fermions

## i. Overview

A representation `R` of a gauge algebra on Weyl fermions is self-conjugate when it is equivalent
to its conjugate `R̄`. Real and pseudoreal representations are the two kinds of self-conjugate
representation. Examples are the doublet of `su(2)`, the adjoint of any gauge algebra and the
defining representation of `sp(2n)`.

In `R̄` a generator `a` acts by `-T_aᵀ`, where `T_a` is its representation matrix in `R`. So
`R` is self-conjugate when there is an invertible matrix `U` with `-T_aᵀ U = U T_a` for every
generator `a`. For the doublet of `su(2)`, `U` is the antisymmetric tensor `ε`.

The cubic anomaly of `R̄` is minus that of `R`, and equivalent representations have the same
cubic anomaly. So a self-conjugate representation is anomaly free. This is why the gauge algebras
all of whose representations are self-conjugate, such as `su(2)` and `sp(2n)`, never spoil
anomaly cancellation.

## ii. Key results

- `FermionRepresentation.IsSelfConjugate` : the representation is equivalent to its conjugate.
- `FermionRepresentation.IsSelfConjugate.isAnomalyFree` : a self-conjugate representation is
  anomaly free.

## iii. Table of contents

- A. Self-conjugate representations
- B. Self-conjugate representations are anomaly free

## iv. References

* J. A. Harvey, TASI 2003 Lectures on Anomalies, page 18, Section 2.2 "Cancellation of gauge
  anomalies", where the anomaly of a real or pseudoreal representation is shown to vanish,
  https://arxiv.org/pdf/hep-th/0509097#page=18 [ref: harvey_2005_anomalies]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (ii), where the `4` of `sp(4)` is used as an anomaly-free representation,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L'] {n : ℕ}

/-!

## A. Self-conjugate representations

-/

/-- A representation of a gauge algebra on Weyl fermions is self-conjugate, that is real or
  pseudoreal, when it is equivalent to its conjugate. There is then an invertible matrix `U` with
  `-T_aᵀ U = U T_a` for every generator `a`, where `T_a` is the representation matrix of `a`. -/
def IsSelfConjugate (R : FermionRepresentation L n) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnit U ∧
    ∀ a, R.conjugate.representationMatrix a * U = U * R.representationMatrix a

/-- Gauge singlets are self-conjugate. -/
lemma isSelfConjugate_trivial (L : Type*) [LieRing L] [LieAlgebra ℝ L] (n : ℕ) :
    (trivial L n).IsSelfConjugate :=
  ⟨1, isUnit_one, fun a => by
    rw [conjugate_trivial, representationMatrix_trivial, zero_mul, mul_zero]⟩

/-- If fermions are in a self-conjugate representation of `L`, they are in a self-conjugate
  representation of any gauge algebra `L'` acting through a map `f : L' → L`. -/
lemma IsSelfConjugate.comp {R : FermionRepresentation L n} (hR : R.IsSelfConjugate)
    (f : L' →ₗ⁅ℝ⁆ L) : (R.comp f).IsSelfConjugate := by
  obtain ⟨U, hU, h⟩ := hR
  exact ⟨U, hU, fun a => by
    simpa only [representationMatrix_conjugate, representationMatrix_comp] using h (f a)⟩

/-- The restriction of a self-conjugate representation to a subalgebra is self-conjugate. -/
lemma IsSelfConjugate.restrict {R : FermionRepresentation L n} (hR : R.IsSelfConjugate)
    (K : LieSubalgebra ℝ L) : (R.restrict K).IsSelfConjugate :=
  hR.comp K.incl

/-!

## B. Self-conjugate representations are anomaly free

Write `T̄_a = -T_aᵀ` for the representation matrix of `a` in the conjugate representation. Since
`T̄_a U = U T_a`, the conjugate representation is equivalent to the original one, and equivalent
representations have the same cubic anomaly
(`cubicAnomaly_eq_of_representationMatrix_mul_eq`). The conjugate representation also has minus
the cubic anomaly of the original one, so the cubic anomaly vanishes.

-/

/-- A self-conjugate representation has the same cubic anomaly as its conjugate. -/
lemma IsSelfConjugate.cubicAnomaly_conjugate_eq {R : FermionRepresentation L n}
    (hR : R.IsSelfConjugate) (a b c : L) :
    R.conjugate.cubicAnomaly a b c = R.cubicAnomaly a b c := by
  obtain ⟨U, hU, h⟩ := hR
  exact R.conjugate.cubicAnomaly_eq_of_representationMatrix_mul_eq R hU (h a) (h b) (h c)

/-- A self-conjugate representation of a gauge algebra on Weyl fermions is anomaly free. -/
lemma IsSelfConjugate.isAnomalyFree {R : FermionRepresentation L n} (hR : R.IsSelfConjugate) :
    R.IsAnomalyFree := fun a b c => by
  have h := hR.cubicAnomaly_conjugate_eq a b c
  rw [cubicAnomaly_conjugate] at h
  linear_combination (-1 / 2 : ℂ) * h

end FermionRepresentation
