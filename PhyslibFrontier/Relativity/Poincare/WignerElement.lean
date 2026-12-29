/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.MomentumAction
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import Mathlib.Analysis.Matrix.MeasurableSpace
/-!

# Wigner elements of the Poincaré cover

## i. Overview

To compare spin states at different momenta, choose a lifted Lorentz transformation from
one reference momentum to each momentum on its orbit. After transforming a state, undo the
choice at the new momentum. What remains fixes the reference momentum and can therefore
act on the internal states through a representation of its little group.
Conversely, fix the initial and final momenta on the orbit. Each lifted little-group element
then determines exactly one lifted Lorentz transformation between them. The translation
part of the Poincaré transformation can be chosen freely because it changes neither the
momentum nor the Wigner element.

For massive particles, the Wigner element is the Wigner rotation in the double cover.
The same construction works for lightlike momenta, where the little group contains more
than rotations.
We use a function on all momenta for convenience. Only its values on the orbit matter.
Measurability is not assumed in general. When the standard transformations depend measurably on
the momentum, so does the Wigner element. This is needed to act on square-integrable wave
functions.

## ii. Key results

- `Lorentz.ISL2C.wignerElement_mem_comap_stabilizer` : the lifted little group property.
- `Lorentz.ISL2C.existsUnique_wignerElement_eq_iff_mem_comap_stabilizer` :
  between two fixed momenta on the orbit,
  each lifted little-group element is the Wigner element of exactly one lifted Lorentz
  transformation.
- `Lorentz.ISL2C.toLorentzGroup_val_apply_inr_momentumAction_smul` : the spatial columns of the
  standard transformation at the new momentum, for a Wigner rotation.
- `Lorentz.ISL2C.wignerElement_eq_one_iff` : when a transformation does not turn the spin.
- `Lorentz.ISL2C.wignerElement_eq_iff` : when a transformation turns the spin by a given
  element.
- `Lorentz.ISL2C.wignerElement_mul` : the cocycle law for successive transformations.
- `Lorentz.ISL2C.exists_wignerElement_mem_comap_stabilizer` : a normalized choice on each orbit.
- `Lorentz.ISL2C.wignerElement_mul_right` : how changing spin frames affects the cocycle.
- `Lorentz.ISL2C.measurable_coe_wignerElement` : measurable standard transformations give a
  measurable Wigner element.

## iii. Table of contents

- A. Return to the reference momentum
- B. Measurability

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (11)–(13).
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, pp. 189–191. The "little group" of a reference momentum is
  introduced there. A Lorentz transformation is then split into factors, one of which belongs to
  the little group. <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/189>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup

/-!

## A. Return to the reference momentum

-/

/-- The Wigner element of a lifted Poincaré transformation `g` at momentum `p`.
Choose lifted standard transformations `L` that take a fixed reference momentum to each
momentum on its orbit. Apply `L p`, then the Lorentz part of `g`, then undo the standard
transformation at the new momentum `momentumAction.smul g p`. The result fixes the reference
momentum. Keeping the lift retains the sign needed for half-integer spin. -/
noncomputable def wignerElement (L : Vector 3 → SL(2, ℂ)) (g : ISL2C) (p : Vector 3) :
    SL(2, ℂ) :=
  (L (momentumAction.smul g p))⁻¹ * g.lorentz * L p

variable (L : Vector 3 → SL(2, ℂ))

/-- If the standard transformations take the reference momentum to the initial and final
momenta respectively, the Wigner element belongs to the lifted little group. -/
lemma wignerElement_mem_comap_stabilizer (g : ISL2C) (q p : Vector 3)
    (hp : toRestrictedLorentzGroup (L p) • q = p)
    (hg : toRestrictedLorentzGroup (L (momentumAction.smul g p)) • q = momentumAction.smul g p) :
    wignerElement L g p ∈ (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, wignerElement, map_mul, map_mul,
    map_inv, mul_smul, hp, mul_smul, inv_smul_eq_iff]
  exact hg.symm

/-- The initial and final spin frames together with the Wigner element recover the
Lorentz part of the Poincaré transformation, including the sign of the lift. -/
lemma lorentz_eq_mul_wignerElement (g : ISL2C) (p : Vector 3) :
    g.lorentz = L (momentumAction.smul g p) * wignerElement L g p * (L p)⁻¹ := by
  simp [wignerElement, mul_assoc]

/-- The Wigner factorization acting on four-vectors. Applying the standard transformation at the
momentum `p` and then the Lorentz part of the lifted Poincaré transformation `g` is the same as
first applying the Wigner element, then the standard transformation at the new momentum
`momentumAction.smul g p`. For example, a
polarization `v` at the reference momentum is turned within the little group before it is carried
to the new momentum. -/
lemma toLorentzGroup_lorentz_smul_toLorentzGroup_smul (g : ISL2C) (p : Vector 3)
    (v : Vector 3) :
    toLorentzGroup g.lorentz • toLorentzGroup (L p) • v =
      toLorentzGroup (L (momentumAction.smul g p)) • toLorentzGroup (wignerElement L g p) • v := by
  rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
  conv_lhs => rw [lorentz_eq_mul_wignerElement L g p, inv_mul_cancel_right]

/-- When the Wigner element of the lifted Poincaré transformation `g` at the momentum `p` is a
rotation, the spatial columns of the standard Lorentz transformation at the new momentum are those
of the Lorentz part of `g` times the standard Lorentz transformation at `p`, rotated back by the
Wigner rotation. -/
lemma toLorentzGroup_val_apply_inr_momentumAction_smul (g : ISL2C) (p : Vector 3)
    (hR : toLorentzGroup (wignerElement L g p) ∈ Rotations 3) (μ : Fin 1 ⊕ Fin 3) (i : Fin 3) :
    (toLorentzGroup (L (momentumAction.smul g p))).1 μ (Sum.inr i) =
      ∑ j, (∑ ν, (toLorentzGroup g.lorentz).1 μ ν * (toLorentzGroup (L p)).1 ν (Sum.inr j)) *
        (toLorentzGroup (wignerElement L g p)).1 (Sum.inr i) (Sum.inr j) := by
  set R : Rotations 3 := ⟨_, hR⟩
  have hR' : toLorentzGroup (wignerElement L g p) = (R : LorentzGroup 3) := rfl
  have hmul : toLorentzGroup g.lorentz * toLorentzGroup (L p) =
      toLorentzGroup (L (momentumAction.smul g p)) * toLorentzGroup (wignerElement L g p) := by
    rw [← map_mul, ← map_mul]
    conv_lhs => rw [lorentz_eq_mul_wignerElement L g p, inv_mul_cancel_right]
  have hcol (j : Fin 3) : ∑ ν, (toLorentzGroup g.lorentz).1 μ ν * (toLorentzGroup (L p)).1 ν
      (Sum.inr j) = ∑ l, (toLorentzGroup (L (momentumAction.smul g p))).1 μ (Sum.inr l) *
        (R : LorentzGroup 3).1 (Sum.inr l) (Sum.inr j) := by
    have h := congrFun (congrFun (congrArg Subtype.val hmul) μ) (Sum.inr j)
    simp only [lorentzGroupIsGroup_mul_coe, Matrix.mul_apply, hR'] at h
    rw [h, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      rotation_val_inl_inr R j, mul_zero, zero_add]
  simp only [hcol, hR', Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, sum_rotation_val_mul_rotation_val R, mul_ite, mul_one,
    mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Wigner element of a lifted Poincaré transformation `g` at the momentum `p` is the identity
exactly when the standard transformation at the new momentum `momentumAction.smul g p` is the
Lorentz part of `g` applied after the standard transformation at `p`. Then the transformation does
not turn the spin. -/
lemma wignerElement_eq_one_iff (g : ISL2C) (p : Vector 3) :
    wignerElement L g p = 1 ↔ L (momentumAction.smul g p) = g.lorentz * L p := by
  rw [wignerElement, mul_assoc, inv_mul_eq_one]

/-- The Wigner element of a lifted Poincaré transformation `g` at the momentum `p` is the spin
transformation `W` exactly when the standard transformation at the new momentum
`momentumAction.smul g p` is `g.lorentz * L p * W⁻¹`. This is the product that applies `W⁻¹`
first, then the standard transformation `L p` at `p`, then the Lorentz part of `g`. -/
lemma wignerElement_eq_iff (g : ISL2C) (p : Vector 3) (W : SL(2, ℂ)) :
    wignerElement L g p = W ↔ L (momentumAction.smul g p) = g.lorentz * L p * W⁻¹ := by
  rw [wignerElement, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm, eq_mul_inv_iff_mul_eq]

/-- Suppose the standard transformations take the reference momentum `q` to the initial
momentum `p` and final momentum `r`. A spin transformation `W` belongs to the lifted little
group exactly when it is the Wigner element of exactly one lifted Lorentz transformation
taking `p` to `r`. We take zero translation since translations do not affect either condition. -/
lemma existsUnique_wignerElement_eq_iff_mem_comap_stabilizer (q p r : Vector 3) (W : SL(2, ℂ))
    (hp : toRestrictedLorentzGroup (L p) • q = p)
    (hr : toRestrictedLorentzGroup (L r) • q = r) :
    (∃! A : SL(2, ℂ), momentumAction.smul (ofSL2C A) p = r ∧
      wignerElement L (ofSL2C A) p = W) ↔
      W ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup := by
  constructor
  · rintro ⟨A, ⟨ha, rfl⟩, _⟩
    exact wignerElement_mem_comap_stabilizer L _ q p hp (by rw [ha, hr])
  intro hW
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff] at hW
  let A := L r * W * (L p)⁻¹
  have ha : momentumAction.smul (ofSL2C A) p = r := by
    rw [momentumAction_smul, lorentz_ofSL2C, show A = L r * W * (L p)⁻¹ from rfl, map_mul,
      map_inv, mul_smul, inv_smul_eq_iff.mpr hp.symm, map_mul, mul_smul, hW, hr]
  refine ⟨A, ⟨ha, ?_⟩, ?_⟩
  · rw [wignerElement, ha, lorentz_ofSL2C]
    simp [A, mul_assoc]
  · rintro B ⟨hb, hw⟩
    simpa only [lorentz_ofSL2C, hb, hw] using lorentz_eq_mul_wignerElement L (ofSL2C B) p

/-- A pure translation contributes no little-group transformation. Its phase in a
momentum eigenstate is separate. -/
@[simp]
lemma wignerElement_ofTranslation (a : SpaceTime 3) (p : Vector 3) :
    wignerElement L (ofTranslation a) p = 1 := by
  simp [wignerElement]

/-- The identity transformation has the trivial Wigner element. -/
@[simp]
lemma wignerElement_one (p : Vector 3) : wignerElement L 1 p = 1 := by
  rw [← ofTranslation_zero, wignerElement_ofTranslation]

/-- The cocycle law for Wigner elements. The Wigner element of the composite transformation
`g * h` at momentum `p` acts by the Wigner element of `h` at `p`, followed by that of `g` at the
momentum produced by `h`. -/
lemma wignerElement_mul (g h : ISL2C) (p : Vector 3) :
    wignerElement L (g * h) p = wignerElement L g (momentumAction.smul h p) *
      wignerElement L h p := by
  simp only [wignerElement, momentumAction_smul, lorentz_mul, map_mul, mul_smul, mul_assoc,
    mul_inv_cancel_left]

/-- On any momentum orbit one can choose lifted standard transformations simultaneously,
with the identity at the reference momentum `q`. Every resulting Wigner element on the
orbit lies in the lifted little group. This is a set-theoretic choice, not a proof of
measurability. -/
lemma exists_wignerElement_mem_comap_stabilizer (q : Vector 3) :
    ∃ L : Vector 3 → SL(2, ℂ), L q = 1 ∧ ∀ p ∈ MulAction.orbit (restricted 3) q,
      toRestrictedLorentzGroup (L p) • q = p ∧ ∀ g : ISL2C,
        wignerElement L g p ∈ (MulAction.stabilizer (restricted 3) q).comap
          toRestrictedLorentzGroup := by
  classical
  have h : ∀ p : Vector 3, ∃ A : SL(2, ℂ), (p = q → A = 1) ∧
      (p ∈ MulAction.orbit (restricted 3) q → toRestrictedLorentzGroup A • q = p) := by
    intro p
    by_cases he : p = q
    · exact ⟨1, fun _ => rfl, fun _ => by simp [he]⟩
    by_cases hp : p ∈ MulAction.orbit (restricted 3) q
    · obtain ⟨Λ, hΛ⟩ := hp
      obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
      exact ⟨A, fun e => (he e).elim, fun _ => hΛ⟩
    exact ⟨1, fun _ => rfl, fun e => (hp e).elim⟩
  choose L hL using h
  refine ⟨L, (hL q).1 rfl, fun p hp => ⟨(hL p).2 hp, fun g => ?_⟩⟩
  apply wignerElement_mem_comap_stabilizer L g q p ((hL p).2 hp)
  apply (hL _).2
  obtain ⟨Λ, rfl⟩ := hp
  exact ⟨toRestrictedLorentzGroup g.lorentz * Λ, mul_smul _ _ _⟩

/-- Changing the standard transformations by right multiplication with a momentum-dependent
little-group element `R` changes the spin frame at each momentum. The Wigner element then
acquires the initial frame change on the right and the inverse final one on the left.
The identity itself holds for arbitrary lifted Lorentz transformations. -/
lemma wignerElement_mul_right (R : Vector 3 → SL(2, ℂ)) (g : ISL2C) (p : Vector 3) :
    wignerElement (fun k => L k * R k) g p =
      (R (momentumAction.smul g p))⁻¹ * wignerElement L g p * R p := by
  simp only [wignerElement, mul_inv_rev, mul_assoc]

/-!

## B. Measurability

-/

/-- If the matrices of the standard transformations depend measurably on the momentum, so does
the matrix of the Wigner element of each lifted Poincaré transformation `g`. This is what is
needed for the induced representation to preserve measurable wave functions, given a measurable
little-group representation. -/
lemma measurable_coe_wignerElement (hL : Measurable fun p => (L p).1) (g : ISL2C) :
    Measurable fun p => (wignerElement L g p).1 := by
  have hg : Measurable fun p : Vector 3 => momentumAction.smul g p :=
    (Vector.actionCLM (toRestrictedLorentzGroup g.lorentz).val).continuous.measurable
  have hA : Measurable fun p => (L (momentumAction.smul g p)).1.adjugate :=
    continuous_id.matrix_adjugate.measurable.comp (hL.comp hg)
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [wignerElement, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun l _ =>
    hA.eval_matrix.mul measurable_const).mul hL.eval_matrix

end Lorentz.ISL2C
