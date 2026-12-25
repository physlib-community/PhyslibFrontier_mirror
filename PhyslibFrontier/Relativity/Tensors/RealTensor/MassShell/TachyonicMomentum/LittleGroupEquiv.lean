/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.TachyonicMomentum.Basic
/-!

# The tachyonic little group as a Lorentz group of one dimension less

## i. Overview

A tachyonic particle has a spacelike four-momentum. In a suitable frame it has zero energy and
moves along one spatial axis `i`. Its four-momentum is then `tachyonicMomentum c m i`, with mass
parameter `m` and the speed of light `c`. Its little group is the group of restricted Lorentz
transformations fixing this four-momentum.

For a nonzero mass parameter these transformations act only on time and on the other spatial
axes. They are the restricted Lorentz transformations of one spatial dimension less, through
`LorentzGroup.insertAxis i`. In this module we state this as an isomorphism of groups,
`Lorentz.Vector.tachyonicLittleGroupEquiv`, from the restricted Lorentz group of `d` spatial
dimensions to the little group in `d + 1` spatial dimensions. In `3 + 1` dimensions the little
group is the restricted Lorentz group `SO⁺(1, 2)` of `2 + 1` dimensions, as in Wigner's
classification.

Representations of the little group can then be given as representations of `SO⁺(1, 2)`, and
induced to the Poincaré group.

## ii. Key results

- `Lorentz.Vector.tachyonicLittleGroupEquiv` : the restricted Lorentz group of `d` spatial
  dimensions is isomorphic to the tachyonic little group in `d + 1` spatial dimensions.
- `Lorentz.Vector.coe_tachyonicLittleGroupEquiv_apply` : the isomorphism sends a Lorentz
  transformation `Λ` to the transformation that acts as `Λ` on time and the other spatial axes.
- `Lorentz.Vector.insertAxis_tachyonicLittleGroupEquiv_symm_apply` : inserting the
  momentum axis into the inverse image of a little-group element gives it back.
- `Lorentz.Vector.tachyonicLittleGroupEquiv_symm_val_apply` : the matrix entries of that
  Lorentz transformation are those of the little-group element away from the momentum axis.

## iii. Table of contents

- A. The isomorphism with the Lorentz group of one dimension less
- B. Matrix entries

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the little group of a spacelike momentum.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 192. The little group of a spacelike four-momentum is the
  homogeneous Lorentz group of `2 + 1` dimensions.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/192>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open LorentzGroup

variable {d : ℕ} {m : ℝ}

/-!

## A. The isomorphism with the Lorentz group of one dimension less

-/

/-- For a nonzero mass parameter `m`, the little group of the zero-energy four-momentum along the
spatial axis `i` is isomorphic to the restricted Lorentz group of one spatial dimension less.
Here `c` is the speed of light. A Lorentz transformation `Λ` of time and the other `d` spatial
axes is sent to the transformation that acts as `Λ` on those axes and leaves the axis `i`
unchanged. In `3 + 1` dimensions this identifies the tachyonic little group with `SO⁺(1, 2)`,
as in Wigner, 1939, section 6, part D. -/
noncomputable def tachyonicLittleGroupEquiv (c : SpeedOfLight) (hm : m ≠ 0) (i : Fin (d + 1)) :
    restricted d ≃* MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m i) :=
  ((Subgroup.equivMapOfInjective _ _ (insertAxis_injective i)).trans
    (MulEquiv.subgroupCongr (map_subtype_stabilizer_tachyonicMomentum hm c i).symm)).trans
    (Subgroup.equivMapOfInjective _ _ (restricted (d + 1)).subtype_injective).symm

/-- The little-group element that the isomorphism assigns to a restricted Lorentz transformation
`Λ` of one spatial dimension less is `insertAxis i Λ`. It acts as `Λ` on time and on the spatial
axes other than the momentum axis `i`, and leaves that axis unchanged. -/
@[simp]
lemma coe_tachyonicLittleGroupEquiv_apply (c : SpeedOfLight) (hm : m ≠ 0) (i : Fin (d + 1))
    (Λ : restricted d) :
    ((tachyonicLittleGroupEquiv c hm i Λ : restricted (d + 1)) : LorentzGroup (d + 1)) =
      insertAxis i Λ := by
  have h := congrArg Subtype.val ((Subgroup.equivMapOfInjective
    (MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m i)) _
    (restricted (d + 1)).subtype_injective).apply_symm_apply
    (MulEquiv.subgroupCongr (map_subtype_stabilizer_tachyonicMomentum hm c i).symm
      (Subgroup.equivMapOfInjective _ _ (insertAxis_injective i) Λ)))
  rw [Subgroup.coe_equivMapOfInjective_apply] at h
  exact h

/-- Take a little-group element `Λ` of the zero-energy four-momentum along the spatial axis `i`.
Applying `insertAxis i` to its inverse image under the isomorphism gives back `Λ`. -/
@[simp]
lemma insertAxis_tachyonicLittleGroupEquiv_symm_apply (c : SpeedOfLight) (hm : m ≠ 0)
    (i : Fin (d + 1))
    (Λ : MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m i)) :
    insertAxis i ((tachyonicLittleGroupEquiv c hm i).symm Λ : LorentzGroup d) = Λ := by
  rw [← coe_tachyonicLittleGroupEquiv_apply c hm i, MulEquiv.apply_symm_apply]

/-!

## B. Matrix entries

-/

/-- Away from the momentum axis `i`, the little-group element assigned to the restricted Lorentz
transformation `Λ` of one spatial dimension less has the matrix entries of `Λ`. Here
`i.succAbove` sends each of the other `d` spatial axes to its place among the `d + 1` axes. -/
lemma tachyonicLittleGroupEquiv_val_map_map (c : SpeedOfLight) (hm : m ≠ 0) (i : Fin (d + 1))
    (Λ : restricted d) (μ ν : Fin 1 ⊕ Fin d) :
    (tachyonicLittleGroupEquiv c hm i Λ).1.1.1 (Sum.map id i.succAbove μ)
      (Sum.map id i.succAbove ν) = Λ.1.1 μ ν := by
  rw [← insertAxis_val_map_map i Λ.1 μ ν, ← coe_tachyonicLittleGroupEquiv_apply c hm i]

/-- The restricted Lorentz transformation of one spatial dimension less that corresponds to a
little-group element `Λ` has the entries of `Λ` on time and on the spatial axes other than the
momentum axis `i`. -/
lemma tachyonicLittleGroupEquiv_symm_val_apply (c : SpeedOfLight) (hm : m ≠ 0) (i : Fin (d + 1))
    (Λ : MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m i))
    (μ ν : Fin 1 ⊕ Fin d) :
    ((tachyonicLittleGroupEquiv c hm i).symm Λ).1.1 μ ν =
      Λ.1.1.1 (Sum.map id i.succAbove μ) (Sum.map id i.succAbove ν) := by
  rw [← tachyonicLittleGroupEquiv_val_map_map c hm i, MulEquiv.apply_symm_apply]

end Vector

end Lorentz
