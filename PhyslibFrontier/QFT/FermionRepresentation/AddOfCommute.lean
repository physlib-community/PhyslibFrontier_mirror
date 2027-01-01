/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.CubicAnomaly
/-!

# Adding two commuting actions on the same fermions

## i. Overview

A gauge algebra can act on the same fermions in two ways that commute with each other. For example,
the Standard Model gauge algebra acts on one generation through its color and weak factors, and
separately through hypercharge. The full action of a generator `a` is then the sum `T_a + T'_a`
of its representation matrices in the two actions. This sum is a representation because the two
actions commute: the commutator of `T_a + T'_a` with `T_b + T'_b` is `[T_a, T_b] + [T'_a, T'_b]`.

## ii. Key results

- `FermionRepresentation.addOfCommute` : the sum of two commuting actions on the same fermions.
- `FermionRepresentation.representationMatrix_addOfCommute` : a generator acts by the sum of its
  two representation matrices.
- `FermionRepresentation.cubicAnomaly_addOfCommute` : when no fermion is acted on by both actions,
  the cubic anomaly is the sum of those of the two actions.

## iii. Table of contents

- A. The sum of two commuting actions
- B. The cubic anomaly of the sum

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4 (the Standard Model
  representation, built from the actions of `U(1)`, `SU(2)` and `SU(3)` on each fermion),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The sum of two commuting actions

-/

/-- The sum of two actions `R` and `R'` of a gauge algebra on the same fermions, where every
  `T_a` of `R` commutes with every `T'_b` of `R'`, as the color and weak action and the
  hypercharge action do in `StandardModel.oneGeneration`. A generator `a` acts by `T_a + T'_a`,
  and the commuting condition makes this sum again a representation. -/
noncomputable def addOfCommute (R R' : FermionRepresentation L n)
    (h : ∀ a b, Commute (R.representationMatrix a) (R'.representationMatrix b)) :
    FermionRepresentation L n where
  toLieHom :=
    { toFun a := R.toLieHom a + R'.toLieHom a
      map_add' a b := by rw [map_add, map_add, add_add_add_comm]
      map_smul' r a := by rw [map_smul, map_smul, smul_add, RingHom.id_apply]
      map_lie' {a b} := Subtype.ext (by
        have hab := (h a b).eq
        have hba := (h b a).eq
        simp only [LieHom.map_lie, Submodule.coe_add, SULieAlgebra.val_bracket, val_toLieHom]
        rw [← smul_add]
        congr 1
        simp only [add_mul, mul_add, hab, hba]
        abel) }

/-- In the sum of two commuting actions, a generator `a` acts by `T_a + T'_a`, the sum of its
  representation matrices in the two actions. -/
@[simp]
lemma representationMatrix_addOfCommute (R R' : FermionRepresentation L n)
    (h : ∀ a b, Commute (R.representationMatrix a) (R'.representationMatrix b)) (a : L) :
    (R.addOfCommute R' h).representationMatrix a =
      R.representationMatrix a + R'.representationMatrix a := rfl

/-!

## B. The cubic anomaly of the sum

-/

/-- The cubic anomaly of the sum of two actions on disjoint sets of fermions is the sum of their
  cubic anomalies. -/
lemma cubicAnomaly_addOfCommute (R R' : FermionRepresentation L n)
    (h : ∀ a b, Commute (R.representationMatrix a) (R'.representationMatrix b))
    (h₁ : ∀ a b, R.representationMatrix a * R'.representationMatrix b = 0)
    (h₂ : ∀ a b, R'.representationMatrix a * R.representationMatrix b = 0) (a b c : L) :
    (R.addOfCommute R' h).cubicAnomaly a b c = R.cubicAnomaly a b c + R'.cubicAnomaly a b c := by
  have h₁' (a b : L) (M : Matrix (Fin n) (Fin n) ℂ) :
      R.representationMatrix a * (R'.representationMatrix b * M) = 0 := by
    rw [← Matrix.mul_assoc, h₁, Matrix.zero_mul]
  have h₂' (a b : L) (M : Matrix (Fin n) (Fin n) ℂ) :
      R'.representationMatrix a * (R.representationMatrix b * M) = 0 := by
    rw [← Matrix.mul_assoc, h₂, Matrix.zero_mul]
  simp only [cubicAnomaly, representationMatrix_addOfCommute, mul_add, add_mul, h₁, h₂, h₁', h₂',
    zero_add, add_zero, Matrix.trace_add]
  abel

end FermionRepresentation
