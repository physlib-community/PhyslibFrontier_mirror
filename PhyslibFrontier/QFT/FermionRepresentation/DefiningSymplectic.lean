/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.CompactSymplectic.LieAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.IsSelfConjugate
/-!

# The defining representation of `sp(2n)` on Weyl fermions

## i. Overview

The gauge algebra `sp(2n)` acts on `2n` left-handed Weyl fermions in its defining way, with each
generator acting by its own matrix. Physicists call this representation the `2n` of `sp(2n)`,
for example the `4` of `sp(4)`.

The `2n` of `sp(2n)` is pseudoreal. A generator `X` obeys `Xᵀ J = -J X`, where `J` is the matrix
of the antisymmetric form, so `J` relates the representation to its conjugate. Hence fermions in
the `2n` of `sp(2n)` are anomaly free.

Allanach, Gripaios and Tooby-Smith use this to find anomaly-free representations of
`su(4) ⊕ sp(4)` on 48 Weyl fermions. Their three examples are

1. `(4, 4) ⊕ (4̄, 1)^⊕4 ⊕ (1, 1)^⊕16`,
2. `(4̄, 4) ⊕ (4, 1)^⊕4 ⊕ (1, 1)^⊕16`,
3. `(4, 1)^⊕4 ⊕ (4̄, 1)^⊕4 ⊕ (1, 4)^⊕4`.

Under `su(4)` each has four `4` and four `4̄`, whose cubic anomalies cancel. Under `sp(4)` each
has four `4`, which are anomaly free. The cancellation under `su(4)` holds for any gauge algebra
and is proved in `TensorProduct.lean`. With the `4` of `sp(4)` of this file, those lemmas give the
three examples.

## ii. Key results

- `FermionRepresentation.definingSymplectic` : `sp(2n)` acting on `2n` fermions in its defining
  way.
- `FermionRepresentation.isSelfConjugate_definingSymplectic` : the `2n` of `sp(2n)` is
  self-conjugate.
- `FermionRepresentation.isAnomalyFree_definingSymplectic` : the `2n` of `sp(2n)` is anomaly
  free.

## iii. Table of contents

- A. The defining representation of `sp(2n)`
- B. The defining representation is anomaly free

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (ii), where three representations of `su(4) ⊕ sp(4)` are shown to be anomaly
  free, https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {n : ℕ}

/-!

## A. The defining representation of `sp(2n)`

-/

/-- The gauge algebra `sp(2n)` acting on `2n` left-handed Weyl fermions in its defining way. For
  `n = 2` it is the `4` of `sp(4)`. -/
noncomputable def definingSymplectic (n : ℕ) : FermionRepresentation (SpLieAlgebra n) (n + n) :=
  (defining (n + n)).restrict (SpLieAlgebra.lieSubalgebra n)

/-- In the defining representation of `sp(2n)`, a generator acts by its own matrix. -/
@[simp]
lemma representationMatrix_definingSymplectic (X : SpLieAlgebra n) :
    (definingSymplectic n).representationMatrix X = X.1.1 := rfl

/-- The gauge algebra `sp(2n)` acts faithfully on fermions in its defining representation. -/
lemma injective_toLieHom_definingSymplectic :
    Function.Injective (definingSymplectic n).toLieHom := Subtype.val_injective

/-!

## B. The defining representation is anomaly free

-/

/-- The defining representation of `sp(2n)` is self-conjugate. It is related to its conjugate by
  the matrix `J` of the antisymmetric form, so it is pseudoreal. -/
lemma isSelfConjugate_definingSymplectic (n : ℕ) : (definingSymplectic n).IsSelfConjugate :=
  ⟨SpLieAlgebra.symplecticMatrix n, SpLieAlgebra.isUnit_symplecticMatrix, fun X => by
    rw [representationMatrix_conjugate, representationMatrix_definingSymplectic, neg_mul,
      X.transpose_val_mul_symplecticMatrix, neg_neg]⟩

/-- Fermions in the defining representation of `sp(2n)` are anomaly free. -/
lemma isAnomalyFree_definingSymplectic (n : ℕ) : (definingSymplectic n).IsAnomalyFree :=
  (isSelfConjugate_definingSymplectic n).isAnomalyFree

end FermionRepresentation
