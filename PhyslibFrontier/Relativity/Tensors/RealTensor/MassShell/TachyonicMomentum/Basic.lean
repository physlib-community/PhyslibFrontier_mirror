/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
public import Physlib.Relativity.SL2C.Cover
public import PhyslibFrontier.Relativity.LorentzGroup.InsertAxis
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Tachyonic
/-!

# The zero-energy tachyonic four-momentum

## i. Overview

A spacelike four-momentum has no rest frame, but it has a frame where its energy vanishes.
There it is purely spatial. The four-momentum `(0, …, m c, …, 0)`, with `m c` in the slot of a
spatial axis, is the standard momentum of the tachyonic orbit in Wigner's classification.
Its little group gives the representations of the Poincaré group with spacelike momentum.

In this module we define this four-momentum and show that it lies on the tachyonic mass shell.
A boost along its axis can give it any energy. In `3 + 1` dimensions, a boost along the z axis
followed by a rotation reaches every four-momentum on the shell. So for a positive mass parameter
the tachyonic mass shell is a single orbit of the restricted Lorentz group. Unlike the massive and
massless shells, it does not split into two orbits by the sign of the energy.
For a nonzero mass parameter, a restricted Lorentz transformation belongs to the little group
exactly when the matrix column along the momentum axis matches the corresponding column of the
identity matrix. The magnitude of the momentum does not matter. These transformations leave the
momentum axis unchanged and act only on time and the other spatial axes. So the little group is
the restricted Lorentz group of one spatial dimension fewer. In `3 + 1` dimensions it is the
restricted Lorentz group `SO⁺(1, 2)` of `2 + 1` dimensions.

In the double cover `SL(2, ℂ)`, a matrix `A` fixes the four-momentum along the axis `i` exactly
when it fixes the Pauli matrix of that axis, `A σ (Sum.inr i) Aᴴ = σ (Sum.inr i)`. For the
y axis this picks out the real matrices. So the lifted little group of the four-momentum along
the y axis is `SL(2, ℝ)`, the double cover of the Lorentz group of `2 + 1` dimensions. We use
the y axis here because in Physlib's convention it gives `SL(2, ℝ)` itself, not a conjugate
copy. By
`Lorentz.Vector.tachyonicMassShell_eq_orbit_of_mem`, the four-momentum along the y axis lies on the
same orbit as the one along the z axis. The lifted rotations about the y axis are real matrices,
so they belong to this lifted little group.

## ii. Key results

- `Lorentz.Vector.tachyonicMomentum` : the zero-energy four-momentum with mass parameter `m` along
  an axis of space.
- `Lorentz.Vector.tachyonicMomentum_mem_tachyonicMassShell` : it lies on the tachyonic mass shell.
- `Lorentz.Vector.boostAxis_smul_tachyonicMomentum` : a boost along the axis gives it an energy.
- `Lorentz.Vector.tachyonicMassShell_eq_orbit_tachyonicMomentum` : in `3 + 1` dimensions and for a
  positive mass parameter, the tachyonic mass shell is the orbit of the four-momentum along the
  z axis under the restricted Lorentz group.
- `Lorentz.Vector.stabilizer_tachyonicMomentum` : the little group for a nonzero mass parameter
  is the stabilizer of the spatial basis vector.
- `Lorentz.Vector.map_subtype_stabilizer_tachyonicMomentum` : the little group for a nonzero mass
  parameter is the restricted Lorentz group of time and the other spatial axes, acting with the
  momentum axis unchanged.
- `Lorentz.Vector.mem_stabilizer_tachyonicMomentum_iff_existsUnique` : each element of the little
  group comes from exactly one restricted Lorentz transformation of time and the other axes.
- `Lorentz.Vector.mem_comap_stabilizer_tachyonicMomentum_iff_mul_pauliMatrix` : an `SL(2, ℂ)`
  matrix fixes the four-momentum along an axis exactly when it fixes that axis's Pauli matrix.
- `Lorentz.Vector.comap_stabilizer_tachyonicMomentum_one_eq_range` : the lifted little group of
  the four-momentum along the y axis is `SL(2, ℝ)`.
- `Lorentz.Vector.mem_comap_stabilizer_tachyonicMomentum_one_iff_existsUnique` : each of its
  elements comes from exactly one matrix of `SL(2, ℝ)`.
- `Lorentz.Vector.rotationAxis_one_mem_comap_stabilizer_tachyonicMomentum_one` : the lifted
  rotations about the y axis belong to the lifted little group of the four-momentum along it.

## iii. Table of contents

- A. The zero-energy four-momentum
- B. Boosts along the axis
- C. The tachyonic momentum orbit
- D. The tachyonic little group
- E. The lifted tachyonic little group

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, p. 186. The representations are sorted by their four-momenta, which
  are timelike, null, zero or spacelike. The timelike and the null ones are sorted again by the
  sign of the energy.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/186>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 192. The little group of a spacelike four-momentum is the
  homogeneous Lorentz group of `2 + 1` dimensions.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/192>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}

/-!

## A. The zero-energy four-momentum

-/

/-- The four-momentum `(0, …, m c, …, 0)` of zero energy, with mass parameter `m` and with
momentum `m c` along the axis `i` of space, where `c` is the speed of light. -/
noncomputable def tachyonicMomentum (c : SpeedOfLight) (m : ℝ) (i : Fin d) : Vector d :=
  (m * c.val) • basis (Sum.inr i)

/-- The zero-energy four-momentum points along the axis, with coefficient `m c`. -/
lemma tachyonicMomentum_eq_smul_basis (i : Fin d) :
    tachyonicMomentum c m i = (m * c.val) • basis (Sum.inr i) := rfl

/-- The zero-energy four-momentum has no energy. -/
@[simp]
lemma timeComponent_tachyonicMomentum (i : Fin d) :
    (tachyonicMomentum c m i).timeComponent = 0 := by
  rw [tachyonicMomentum_eq_smul_basis, timeComponent_smul, timeComponent_basis_sum_inr, mul_zero]

/-- The momentum of the zero-energy four-momentum is `m c` along its axis. -/
@[simp]
lemma spatialPart_tachyonicMomentum (i : Fin d) :
    (tachyonicMomentum c m i).spatialPart = (m * c.val) • EuclideanSpace.single i 1 := by
  rw [tachyonicMomentum_eq_smul_basis, spatialPart_smul, spatialPart_basis_inr]

/-- The zero-energy four-momentum lies on the tachyonic mass shell of its mass parameter. -/
lemma tachyonicMomentum_mem_tachyonicMassShell (i : Fin d) :
    tachyonicMomentum c m i ∈ tachyonicMassShell c m := by
  rw [mem_tachyonicMassShell_iff, minkowskiProduct_self_eq_sq_sub,
    timeComponent_tachyonicMomentum, spatialPart_tachyonicMomentum, norm_smul, PiLp.norm_single,
    norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  ring

open Dimension UnitDependent LTMCTUnitChoices

/-- The zero-energy four-momentum scales as mass times velocity under a change of units. -/
lemma tachyonicMomentum_isDimensionallyCorrect (i : Fin d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨tachyonicMomentum c m.val i⟩ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d))) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  apply WithDim.ext
  simp only [scaleUnit_apply_fun, WithDim.scaleUnit_val, tachyonicMomentum_eq_smul_basis,
    SpeedOfLight.scaleUnit_val, NNReal.smul_def, smul_eq_mul, smul_smul]
  rw [mul_mul_mul_comm, ← NNReal.coe_mul, ← map_mul, ← mul_assoc, ← NNReal.coe_mul,
    dimScale_mul_symm, NNReal.coe_one, one_mul]

/-!

## B. Boosts along the axis

-/

/-- Physlib's boost `LorentzGroup.boostAxis i t` along the axis `i`, with a real parameter
`t ≠ 0`, gives the zero-energy four-momentum the time component `-(m c) (t² - t⁻²) / 2`, so the
energy is `c` times this. Its momentum along the axis becomes `(m c) (t² + t⁻²) / 2`. For `t > 0`
the rapidity is `η = 2 log t`, so these are `-(m c) sinh η` and `(m c) cosh η`. -/
lemma boostAxis_smul_tachyonicMomentum (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    LorentzGroup.boostAxis i t ht • tachyonicMomentum c m i =
      (-(m * c.val * (t ^ 2 - t⁻¹ ^ 2) / 2)) • basis (Sum.inl 0) +
        (m * c.val * (t ^ 2 + t⁻¹ ^ 2) / 2) • basis (Sum.inr i) := by
  ext μ
  rw [smul_eq_sum, Fintype.sum_sum_type, apply_add, apply_smul, apply_smul, basis_apply,
    basis_apply]
  rcases μ with μ | j
  · simp [Fin.fin_one_eq_zero μ, LorentzGroup.boostAxis_apply, tachyonicMomentum_eq_smul_basis,
      basis_apply]
    ring
  · by_cases hj : j = i
    · subst hj
      simp [LorentzGroup.boostAxis_apply, tachyonicMomentum_eq_smul_basis, basis_apply]
      ring
    · simp [LorentzGroup.boostAxis_apply, tachyonicMomentum_eq_smul_basis, basis_apply, hj,
        Ne.symm hj]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The boosted zero-energy four-momentum still scales as mass times velocity under a change of
units. -/
lemma boostAxis_smul_tachyonicMomentum_isDimensionallyCorrect (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨LorentzGroup.boostAxis i t ht • tachyonicMomentum c m.val i⟩ :
        WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3))) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  apply WithDim.ext
  simp only [scaleUnit_apply_fun, WithDim.scaleUnit_val, tachyonicMomentum_eq_smul_basis]
  rw [← actionCLM_apply, ← actionCLM_apply, map_smul, map_smul, actionCLM_apply]
  simp only [SpeedOfLight.scaleUnit_val, NNReal.smul_def, smul_eq_mul, smul_smul]
  rw [mul_mul_mul_comm, ← NNReal.coe_mul, ← map_mul, ← mul_assoc, ← NNReal.coe_mul,
    dimScale_mul_symm, NNReal.coe_one, one_mul]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The explicit time component and momentum of the boosted zero-energy four-momentum scale as
mass times velocity under a change of units. -/
lemma boostAxis_smul_tachyonicMomentum_eq_isDimensionallyCorrect (i : Fin 3) (t : ℝ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨(-(m.val * c.val * (t ^ 2 - t⁻¹ ^ 2) / 2)) • basis (Sum.inl 0) +
        (m.val * c.val * (t ^ 2 + t⁻¹ ^ 2) / 2) • basis (Sum.inr i)⟩ :
        WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3))) := by
  by_cases ht : t = 0
  · subst ht
    rw [isDimensionallyCorrect_fun_iff]
    intro u v c
    funext m
    apply WithDim.ext
    simp [WithDim.scaleUnit_val]
  · simpa only [boostAxis_smul_tachyonicMomentum] using
      boostAxis_smul_tachyonicMomentum_isDimensionallyCorrect i t ht

/-!

## C. The tachyonic momentum orbit

-/

/-- In `3 + 1` dimensions and for a positive mass parameter, the tachyonic mass shell is the
orbit of the zero-energy four-momentum along the z axis (axis `2`) under the restricted Lorentz
group. A boost along the z axis sets the energy and a rotation sets the direction of motion. -/
lemma tachyonicMassShell_eq_orbit_tachyonicMomentum (hm : 0 < m) :
    (tachyonicMassShell c m : Set (Vector 3)) =
      MulAction.orbit (LorentzGroup.restricted 3) (tachyonicMomentum c m 2) := by
  ext p
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := LorentzGroup.exists_rotation_smul_eq p
    have hmc := mul_pos hm c.pos
    have hP : ‖p.spatialPart‖ ^ 2 = p.timeComponent ^ 2 + (m * c.val) ^ 2 := by
      rw [mem_tachyonicMassShell_iff, minkowskiProduct_self_eq_sq_sub] at hp
      linarith
    have hsum : 0 < ‖p.spatialPart‖ + p.timeComponent := by
      nlinarith [norm_nonneg p.spatialPart]
    set t := √(m * c.val / (‖p.spatialPart‖ + p.timeComponent))
    have ht2 : t ^ 2 = m * c.val / (‖p.spatialPart‖ + p.timeComponent) :=
      Real.sq_sqrt (div_pos hmc hsum).le
    have ht : t ≠ 0 := (Real.sqrt_pos.mpr (div_pos hmc hsum)).ne'
    have hB : LorentzGroup.boostAxis 2 t ht • (tachyonicMomentum c m 2 : Vector 3) =
        p.timeComponent • basis (Sum.inl 0) + ‖p.spatialPart‖ • basis (Sum.inr 2) := by
      rw [boostAxis_smul_tachyonicMomentum, inv_pow, ht2, inv_div]
      congr 2 <;> field_simp <;> nlinarith
    refine ⟨⟨R.1, LorentzGroup.rotations_subset_restricted 3 R.2⟩ *
      Lorentz.SL2C.toRestrictedLorentzGroup (Lorentz.SL2C.boostAxis 2 t ht), ?_⟩
    exact (mul_smul _ _ _).trans ((congrArg (R.1 • ·) hB).trans hR)
  · rintro ⟨Λ, rfl⟩
    exact (lorentzGroup_smul_mem_tachyonicMassShell_iff Λ.1).mpr
      (tachyonicMomentum_mem_tachyonicMassShell 2)

/-- Membership in the tachyonic momentum orbit, for a positive mass parameter, is independent of
units. -/
lemma mem_orbit_tachyonicMomentum_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      0 < m.val ∧ p.val ∈ MulAction.orbit (LorentzGroup.restricted 3)
        (tachyonicMomentum c m.val 2)) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  have h := NNReal.coe_pos.mpr (dimScale_pos v u M𝓭)
  apply propext
  rw [mul_pos_iff_of_pos_left h]
  refine and_congr_right fun hm => ?_
  rw [← tachyonicMassShell_eq_orbit_tachyonicMomentum (mul_pos h hm),
    ← tachyonicMassShell_eq_orbit_tachyonicMomentum hm]
  apply smul_mem_tachyonicMassShell_iff (NNReal.coe_pos.mpr (dimScale_pos v u _))
  rw [SpeedOfLight.scaleUnit_val, mul_mul_mul_comm _ m.val, ← NNReal.coe_mul, ← map_mul]

/-!

## D. The tachyonic little group

-/

open LorentzGroup

/-- For a nonzero mass parameter the restricted Lorentz transformations fixing the standard
spacelike momentum are exactly those fixing the corresponding spatial basis vector. -/
lemma stabilizer_tachyonicMomentum (hm : m ≠ 0) (c : SpeedOfLight) (i : Fin d) :
    MulAction.stabilizer (restricted d) (tachyonicMomentum c m i) =
      MulAction.stabilizer (restricted d) (basis (Sum.inr i)) := by
  ext Λ
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, tachyonicMomentum_eq_smul_basis,
    Subgroup.smul_def, ← actionCLM_apply, map_smul, actionCLM_apply,
    (smul_right_injective (Vector d) (mul_ne_zero hm c.pos.ne')).eq_iff, Subgroup.smul_def]

/-- For a nonzero mass parameter, membership in the tachyonic little group requires precisely
that the column along the momentum axis agree with the same column of the identity matrix. -/
lemma mem_stabilizer_tachyonicMomentum_iff (hm : m ≠ 0) (i : Fin d) (Λ : restricted d) :
    Λ ∈ MulAction.stabilizer (restricted d) (tachyonicMomentum c m i) ↔
      ∀ μ, Λ.1.1 μ (Sum.inr i) = if Sum.inr i = μ then 1 else 0 := by
  rw [stabilizer_tachyonicMomentum hm, mem_stabilizer_basis_iff]

/-- Changing mass and velocity units leaves the tachyonic little group unchanged, even in
the degenerate case where the momentum vanishes and the entire group fixes it. -/
lemma stabilizer_tachyonicMomentum_isDimensionallyCorrect (i : Fin d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      MulAction.stabilizer (restricted d) (tachyonicMomentum c m.val i)) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  rw [scaleUnit_apply_fun_left, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  by_cases hm : m.val = 0
  · simp [hm, tachyonicMomentum_eq_smul_basis]
  rw [stabilizer_tachyonicMomentum hm, stabilizer_tachyonicMomentum
    (mul_ne_zero (NNReal.coe_ne_zero.mpr (dimScale_pos v u M𝓭).ne') hm)]

/-- For a nonzero mass parameter, the little group of the zero-energy four-momentum along the
spatial axis `i` consists of the restricted Lorentz transformations of time and the other `d`
spatial axes, acting with the axis `i` unchanged. In `3 + 1` dimensions this is the restricted
Lorentz group `SO⁺(1, 2)` of `2 + 1` dimensions, as in Wigner, 1939, section 6, part D. -/
lemma map_subtype_stabilizer_tachyonicMomentum (hm : m ≠ 0) (c : SpeedOfLight)
    (i : Fin (d + 1)) :
    (MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m i)).map
      (restricted (d + 1)).subtype = (restricted d).map (insertAxis i) := by
  rw [stabilizer_tachyonicMomentum hm, map_insertAxis_restricted]

/-- Changing mass and velocity units leaves the tachyonic little group, as a group of Lorentz
transformations, unchanged. -/
lemma map_subtype_stabilizer_tachyonicMomentum_isDimensionallyCorrect (i : Fin (d + 1)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m.val i)).map
        (restricted (d + 1)).subtype) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  rw [scaleUnit_apply_fun_left, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  by_cases hm : m.val = 0
  · simp [hm, tachyonicMomentum_eq_smul_basis]
  rw [map_subtype_stabilizer_tachyonicMomentum hm, map_subtype_stabilizer_tachyonicMomentum
    (mul_ne_zero (NNReal.coe_ne_zero.mpr (dimScale_pos v u M𝓭).ne') hm)]

/-- For a nonzero mass parameter, a restricted Lorentz transformation `Λ` fixes the zero-energy
four-momentum along the spatial axis `i` exactly when it comes from one, and only one,
restricted Lorentz transformation of time and the other spatial axes. -/
lemma mem_stabilizer_tachyonicMomentum_iff_existsUnique (hm : m ≠ 0) (c : SpeedOfLight)
    (i : Fin (d + 1)) (Λ : restricted (d + 1)) :
    Λ ∈ MulAction.stabilizer (restricted (d + 1)) (tachyonicMomentum c m i) ↔
      ∃! Λ' : restricted d, insertAxis i Λ' = Λ := by
  rw [← Subgroup.mem_map_iff_mem (restricted (d + 1)).subtype_injective,
    map_subtype_stabilizer_tachyonicMomentum hm, Subgroup.mem_map, Subgroup.subtype_apply]
  constructor
  · rintro ⟨Λ', hΛ', hΛ⟩
    exact ⟨⟨Λ', hΛ'⟩, hΛ, fun Λ'' h => Subtype.ext (insertAxis_injective i (h.trans hΛ.symm))⟩
  · rintro ⟨Λ', hΛ, -⟩
    exact ⟨Λ', Λ'.2, hΛ⟩

/-!

## E. The lifted tachyonic little group

-/

open MatrixGroups SL2C PauliMatrix Matrix

/-- Take a nonzero mass parameter and a spatial axis. An `SL(2, ℂ)` matrix `A` fixes the
zero-energy four-momentum along that axis exactly when it fixes the Pauli matrix of that axis
under `M ↦ A M Aᴴ`. This is how `SL(2, ℂ)` acts on four-vectors written as self-adjoint
matrices, so the lifted little group is the stabilizer of that Pauli matrix. -/
lemma mem_comap_stabilizer_tachyonicMomentum_iff_mul_pauliMatrix (hm : m ≠ 0) (i : Fin 3)
    (A : SL(2, ℂ)) :
    A ∈ (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m i)).comap
      toRestrictedLorentzGroup ↔ A.1 * σ (Sum.inr i) * A.1ᴴ = σ (Sum.inr i) := by
  have hA : (toRestrictedLorentzGroup A).1 = toLorentzGroup A := rfl
  have hσ := pauliSelfAdjoint'_inr_val i
  rw [Subgroup.mem_comap, mem_stabilizer_tachyonicMomentum_iff hm, hA]
  constructor
  · intro h
    have hs := toSelfAdjointMap_basis (M := A) (Sum.inr i)
    simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at hs
    have hv := congrArg Subtype.val hs
    rw [toSelfAdjointMap_apply_coe] at hv
    simpa [pauliBasis', hσ] using hv
  · intro h μ
    apply Complex.ofReal_injective
    rw [toLorentzGroup_eq_trace, hσ, Matrix.mul_neg, Matrix.neg_mul, h, ← hσ,
      trace_pauliSelfAdjoint'_mul]
    rcases eq_or_ne μ (Sum.inr i) with rfl | hμ
    · simp
    · simp [hμ, Ne.symm hμ]

/-- Take a nonzero mass parameter and the zero-energy four-momentum along the y axis (axis `1`).
An `SL(2, ℂ)` matrix fixes it exactly when all four of its entries are real. With
`σ (Sum.inr 1) = !![0, -Complex.I; Complex.I, 0]`, every `A` of determinant one obeys
`A σ (Sum.inr 1) Aᵀ = σ (Sum.inr 1)`, the invariance of the spinor metric. So
`A σ (Sum.inr 1) Aᴴ = σ (Sum.inr 1)` holds exactly when `Aᴴ = Aᵀ`. -/
lemma mem_comap_stabilizer_tachyonicMomentum_one_iff (hm : m ≠ 0) (A : SL(2, ℂ)) :
    A ∈ (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
      toRestrictedLorentzGroup ↔ ∀ j k, (A.1 j k).im = 0 := by
  rw [mem_comap_stabilizer_tachyonicMomentum_iff_mul_pauliMatrix hm]
  have hT := mul_pauliMatrix_inr_one_mul_transpose A
  have hinv : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  constructor
  · intro h
    have key (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : A.1 * σ (Sum.inr 1) * B = σ (Sum.inr 1)) :
        B = σ (Sum.inr 1) * (A⁻¹).1 * σ (Sum.inr 1) := by
      have hs : σ (Sum.inr 1) * (A⁻¹).1 * (A.1 * σ (Sum.inr 1) * B) = B := by
        rw [Matrix.mul_assoc (σ (Sum.inr 1)), ← Matrix.mul_assoc (A⁻¹).1,
          ← Matrix.mul_assoc (A⁻¹).1, hinv, Matrix.one_mul, ← Matrix.mul_assoc,
          pauliMatrix_mul_self, Matrix.one_mul]
      rw [← hs, hB]
    have hHT : A.1ᴴ = A.1ᵀ := (key _ h).trans (key _ hT).symm
    intro j k
    have hjk := congrFun (congrFun hHT k) j
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hjk
    exact Complex.conj_eq_iff_im.mp hjk
  · intro h
    have hHT : A.1ᴴ = A.1ᵀ := by
      ext j k
      rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact Complex.conj_eq_iff_im.mpr (h k j)
    rw [hHT, hT]

/-- For a nonzero mass parameter, the lifted little group of the zero-energy four-momentum along
the y axis is `SL(2, ℝ)`, seen inside `SL(2, ℂ)` as its real matrices. `SL(2, ℝ)` is the double
cover of the restricted Lorentz group of `2 + 1` dimensions. This is the Lorentz group of the time,
x and z directions, which the momentum along the y axis leaves free. -/
lemma comap_stabilizer_tachyonicMomentum_one_eq_range (hm : m ≠ 0) :
    (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
      toRestrictedLorentzGroup =
      (Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range := by
  ext A
  rw [mem_comap_stabilizer_tachyonicMomentum_one_iff hm, MonoidHom.mem_range]
  constructor
  · intro h
    have hM : Complex.ofRealHom.mapMatrix (Matrix.of fun j k => (A.1 j k).re) = A.1 := by
      ext j k
      exact Complex.ext rfl (h j k).symm
    have hdet : (Matrix.of fun j k => (A.1 j k).re).det = 1 := by
      apply Complex.ofReal_injective
      rw [← Complex.ofRealHom_eq_coe, RingHom.map_det, hM, A.2, Complex.ofReal_one]
    exact ⟨⟨_, hdet⟩, Subtype.ext hM⟩
  · rintro ⟨B, rfl⟩ j k
    simp

/-- For a nonzero mass parameter, an `SL(2, ℂ)` matrix lies in the lifted little group of the
zero-energy four-momentum along the y axis exactly when it comes from one, and only one, matrix
of `SL(2, ℝ)`. So the lifted little group is a copy of `SL(2, ℝ)`. -/
lemma mem_comap_stabilizer_tachyonicMomentum_one_iff_existsUnique (hm : m ≠ 0) (A : SL(2, ℂ)) :
    A ∈ (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
      toRestrictedLorentzGroup ↔
      ∃! B : SL(2, ℝ), Matrix.SpecialLinearGroup.map Complex.ofRealHom B = A := by
  rw [comap_stabilizer_tachyonicMomentum_one_eq_range hm, MonoidHom.mem_range]
  refine ⟨fun ⟨B, hB⟩ => ⟨B, hB, fun B' hB' => ?_⟩, fun h => h.exists⟩
  ext j k
  have hjk := congrArg (fun A : SL(2, ℂ) => A.1 j k) (hB'.trans hB.symm)
  simpa using hjk

/-- For a nonzero mass parameter, Physlib's lifted boosts `SL2C.boostAxis` along the x and
z axes lie in the lifted little group of the zero-energy four-momentum along the y axis. A boost
perpendicular to the momentum leaves it unchanged. Their matrices are real. -/
lemma boostAxis_mem_comap_stabilizer_tachyonicMomentum_one (hm : m ≠ 0) (j : Fin 3)
    (hj : j ≠ 1) (t : ℝ) (ht : t ≠ 0) :
    SL2C.boostAxis j t ht ∈
      (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
        toRestrictedLorentzGroup := by
  rw [mem_comap_stabilizer_tachyonicMomentum_one_iff hm]
  intro a b
  fin_cases j
  · fin_cases a <;> fin_cases b <;> simp [← Complex.ofReal_inv]
  · exact absurd rfl hj
  · fin_cases a <;> fin_cases b <;> simp [← Complex.ofReal_inv]

/-- For a nonzero mass parameter, the lifted rotation `SL2C.rotationAxis 1 θ` by the angle `θ`
about the y axis lies in the lifted little group of the zero-energy four-momentum along that axis.
A rotation about the direction of motion leaves the momentum unchanged. Its matrix is real. -/
lemma rotationAxis_one_mem_comap_stabilizer_tachyonicMomentum_one (hm : m ≠ 0) (θ : ℝ) :
    rotationAxis 1 θ ∈
      (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
        toRestrictedLorentzGroup := by
  rw [mem_comap_stabilizer_tachyonicMomentum_one_iff hm, coe_rotationAxis_one]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

end Vector

end Lorentz
