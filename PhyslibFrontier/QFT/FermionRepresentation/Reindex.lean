/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Renumbering the fermions of a representation

## i. Overview

The numbering of the `n` left-handed Weyl fermions on which a gauge algebra acts is a convention,
and two models of the same fermions often number them differently. For example, the Standard
Model lists one generation multiplet by multiplet, while the Pati–Salam model lists the quark and
lepton doublets, the `(4, 2, 1)`, first.

Renumbering the fermions by a bijection `σ` moves the fermion `i` to the place `σ i`. The entry
`(σ i, σ j)` of each new representation matrix is the entry `(i, j)` of the old one. This is a
change of basis of the fermion fields, so it changes neither the cubic anomaly nor whether the
action is faithful.

The numbers `n` and `m` of fermions before and after are equal, but they can be written in
different ways. For example, the `5̄ ⊕ 10 ⊕ 1` of `su(5)` has `5 + 10 + 1` fermions, and one
generation of the Standard Model with a right-handed neutrino has `16`.

## ii. Key results

- `FermionRepresentation.reindex` : a representation with its fermions renumbered.
- `FermionRepresentation.cubicAnomaly_reindex` : renumbering does not change the cubic anomaly.
- `FermionRepresentation.isAnomalyFree_reindex_iff` : the renumbered fermions are anomaly free
  exactly when the original ones are.
- `FermionRepresentation.injective_toLieHom_reindex` : a faithful action stays faithful.

## iii. Table of contents

- A. Renumbering the fermions
- B. The cubic anomaly and faithfulness

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  a linear change of variables of the fermion fields gives an equivalent theory,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

open Matrix

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n m : ℕ}

/-!

## A. Renumbering the fermions

The rows and columns of each representation matrix are relabelled with the matrix algebra
isomorphism `Matrix.reindexAlgEquiv` along the bijection.

-/

/-- The representation `R` of a gauge algebra on `n` Weyl fermions, with the fermions renumbered
  by the bijection `σ`. The fermion `i` becomes the fermion `σ i`. -/
noncomputable def reindex (R : FermionRepresentation L n) (σ : Fin n ≃ Fin m) :
    FermionRepresentation L m where
  toLieHom :=
    { toFun a := SULieAlgebra.ofMatrix (reindexAlgEquiv ℂ ℂ σ (R.representationMatrix a))
        (by
          rw [coe_reindexAlgEquiv, star_eq_conjTranspose, conjTranspose_reindex,
            ← star_eq_conjTranspose, star_representationMatrix])
        (by rw [trace_map, trace_representationMatrix])
      map_add' a b := Subtype.ext (by
        simp only [representationMatrix_add, map_add, SULieAlgebra.val_ofMatrix,
          Submodule.coe_add])
      map_smul' r a := Subtype.ext (by
        simp only [representationMatrix_smul, SULieAlgebra.val_ofMatrix, RingHom.id_apply,
          Submodule.coe_smul_of_tower]
        rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul])
      map_lie' {a b} := Subtype.ext (by
        simp only [representationMatrix_lie, SULieAlgebra.val_ofMatrix, SULieAlgebra.val_bracket,
          map_smul, map_sub, map_mul]) }

/-- After the fermions are renumbered by `σ`, a generator `a` acts by its representation matrix
  `T_a` with rows and columns relabelled by `σ`. -/
lemma representationMatrix_reindex (R : FermionRepresentation L n) (σ : Fin n ≃ Fin m)
    (a : L) :
    (R.reindex σ).representationMatrix a = reindexAlgEquiv ℂ ℂ σ (R.representationMatrix a) :=
  rfl

/-- After the fermions are renumbered by `σ`, the entry of a representation matrix between the
  fermions `i` and `j` is its old entry between the fermions that were moved to `i` and `j`. -/
@[simp]
lemma representationMatrix_reindex_apply (R : FermionRepresentation L n)
    (σ : Fin n ≃ Fin m) (a : L) (i j : Fin m) :
    (R.reindex σ).representationMatrix a i j = R.representationMatrix a (σ.symm i) (σ.symm j) :=
  rfl

/-!

## B. The cubic anomaly and faithfulness

-/

/-- Renumbering the fermions does not change the cubic anomaly. -/
@[simp]
lemma cubicAnomaly_reindex (R : FermionRepresentation L n) (σ : Fin n ≃ Fin m)
    (a b c : L) : (R.reindex σ).cubicAnomaly a b c = R.cubicAnomaly a b c := by
  simp only [cubicAnomaly, representationMatrix_reindex, ← map_mul, ← map_add, trace_map]

/-- The renumbered fermions are anomaly free exactly when the original ones are. -/
@[simp]
lemma isAnomalyFree_reindex_iff (R : FermionRepresentation L n) (σ : Fin n ≃ Fin m) :
    (R.reindex σ).IsAnomalyFree ↔ R.IsAnomalyFree := by
  simp [IsAnomalyFree]

/-- If the gauge algebra acts faithfully on the fermions, it still acts faithfully after they are
  renumbered. -/
lemma injective_toLieHom_reindex {R : FermionRepresentation L n} (σ : Fin n ≃ Fin m)
    (hR : Function.Injective R.toLieHom) : Function.Injective (R.reindex σ).toLieHom :=
  fun a b h => hR <| Subtype.ext <| (reindexAlgEquiv ℂ ℂ σ).injective <| by
    simpa [val_toLieHom, representationMatrix_reindex] using congrArg Subtype.val h

end FermionRepresentation
