/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.IsCollisionInvariant.Basic
/-!

# The change of a collision invariant across a spatial momentum transfer

## i. Overview

A one-particle quantity `q` is a collision invariant when it is conserved in every elastic
scattering of two particles of the same mass `m`. The Coleman–Mandula theorem needs the converse
of collision invariance. In two or more space dimensions, a continuous collision invariant is a
linear function of the four-momentum plus a constant. This module takes the first step of that
converse.

Two four-momenta on the mass shell with the same energy differ by a purely spatial momentum `u`.
The change `q p - q k` of a collision invariant between them depends only on `u`. We call it the
change across the spatial momentum transfer `u`, `spatialTransferChange c m q u`.

Four momenta of the same size at the corners of a rectangle centred at zero momentum scatter
into each other. So the change across the sum of two perpendicular transfers is the sum of the
two changes. With a second axis of space, this makes the change additive along each axis, and
then additive in the transfer. So in two or more space dimensions, subtracting the change across
the momentum from a collision invariant leaves a collision invariant that depends only on the
energy.

An additive function need not be linear, since nothing here assumes that `q` is continuous. The
file `MassShell/IsCollisionInvariant/Additive.lean` treats the dependence on the energy, and
`MassShell/IsCollisionInvariant/Linear.lean` uses continuity to get linearity.

## ii. Key results

- `Lorentz.Vector.spatialTransferChange` : the change of a one-particle quantity across a spatial
  momentum transfer at fixed energy.
- `Lorentz.Vector.IsCollisionInvariant.sub_eq_spatialTransferChange` : the change of a collision
  invariant between two four-momenta of the same energy.
- `Lorentz.Vector.IsCollisionInvariant.spatialTransferChange_add_of_inner_eq_zero` : the change
  across perpendicular transfers adds up.
- `Lorentz.Vector.IsCollisionInvariant.spatialTransferChange_add` : in two or more space
  dimensions, the change is additive in the transfer.
- `Lorentz.Vector.IsCollisionInvariant.exists_eq_spatialTransferChange_add` : in two or more
  space dimensions, a collision invariant is an additive function of the momentum plus a
  function of the energy.

## iii. Table of contents

- A. The change across a spatial momentum transfer
- B. Perpendicular transfers
- C. Additivity in two or more space dimensions
- D. Momentum and energy

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum in elastic scattering
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

namespace Lorentz

namespace Vector

open InnerProductSpace

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}
variable {A : Type*} [AddCommGroup A] {q : Vector d → A}

noncomputable section

/-!

## A. The change across a spatial momentum transfer

-/

/-- The change of a one-particle quantity `q` across the spatial momentum transfer `u` at fixed
energy. It is the value of `q` at the four-momentum on the mass shell of mass `m` with momentum
`2⁻¹ • u`, half the transfer, minus its value at the four-momentum with the opposite momentum
`-(2⁻¹ • u)`. The two four-momenta have the same energy. -/
def spatialTransferChange (c : SpeedOfLight) (m : ℝ) (q : Vector d → A)
    (u : EuclideanSpace ℝ (Fin d)) : A :=
  q (ofTemporalComponent √((m * c.val) ^ 2 + ‖(2 : ℝ)⁻¹ • u‖ ^ 2) +
      ofSpatialComponent ((2 : ℝ)⁻¹ • u)) -
    q (ofTemporalComponent √((m * c.val) ^ 2 + ‖-((2 : ℝ)⁻¹ • u)‖ ^ 2) +
      ofSpatialComponent (-((2 : ℝ)⁻¹ • u)))

/-- A one-particle quantity does not change when no momentum is transferred. -/
@[simp]
lemma spatialTransferChange_zero : spatialTransferChange c m q 0 = 0 := by
  simp [spatialTransferChange]

/-- Reversing a spatial momentum transfer reverses the change of a one-particle quantity. -/
lemma spatialTransferChange_neg (u : EuclideanSpace ℝ (Fin d)) :
    spatialTransferChange c m q (-u) = -spatialTransferChange c m q u := by
  rw [spatialTransferChange, spatialTransferChange, _root_.smul_neg, neg_neg, neg_sub]

/-- The change of a collision invariant between two four-momenta on the mass shell of a nonzero
mass with the same energy is its change across their difference in momentum. -/
lemma IsCollisionInvariant.sub_eq_spatialTransferChange (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) {p k : Vector d} (hp : p ∈ massShell c m) (hk : k ∈ massShell c m)
    (h : p.timeComponent = k.timeComponent) :
    q p - q k = spatialTransferChange c m q (p.spatialPart - k.spatialPart) := by
  refine hq.sub_eq_sub hp hk (ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell hm _)
    (ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell hm _) ?_
  refine sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart ?_ ?_)
  · simp [h]
  · simp only [spatialPart_sub, spatialPart_ofTemporalComponent_add_ofSpatialComponent]
    module

/-!

## B. Perpendicular transfers

-/

/-- The change of a collision invariant across the sum of two perpendicular spatial momentum
transfers is the sum of its changes across each. -/
lemma IsCollisionInvariant.spatialTransferChange_add_of_inner_eq_zero
    (hq : IsCollisionInvariant c m q) (hm : m ≠ 0) {u v : EuclideanSpace ℝ (Fin d)}
    (huv : ⟪u, v⟫_ℝ = 0) :
    spatialTransferChange c m q (u + v) =
      spatialTransferChange c m q u + spatialTransferChange c m q v := by
  obtain ⟨p, hp, hp'⟩ := exists_mem_massShell_spatialPart_eq (c := c) hm ((2 : ℝ)⁻¹ • (u + v))
  obtain ⟨k, hk, hk'⟩ := exists_mem_massShell_spatialPart_eq (c := c) hm (-((2 : ℝ)⁻¹ • (u + v)))
  obtain ⟨l, hl, hl'⟩ := exists_mem_massShell_spatialPart_eq (c := c) hm ((2 : ℝ)⁻¹ • (v - u))
  have hpk : p.timeComponent = k.timeComponent :=
    timeComponent_eq_of_mem_massShell_of_norm_eq hp hk (by rw [hp', hk', norm_neg])
  have hpl : p.timeComponent = l.timeComponent := by
    refine timeComponent_eq_of_mem_massShell_of_norm_eq hp hl ?_
    rw [hp', hl', norm_smul, norm_smul]
    congr 1
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_add_sq_real, norm_sub_sq_real, huv, real_inner_comm, huv]
    ring
  have h₁ := hq.sub_eq_spatialTransferChange hm hp hk hpk
  have h₂ := hq.sub_eq_spatialTransferChange hm hp hl hpl
  have h₃ := hq.sub_eq_spatialTransferChange hm hl hk (hpl.symm.trans hpk)
  rw [hp', hk', show (2 : ℝ)⁻¹ • (u + v) - -((2 : ℝ)⁻¹ • (u + v)) = u + v by module] at h₁
  rw [hp', hl', show (2 : ℝ)⁻¹ • (u + v) - (2 : ℝ)⁻¹ • (v - u) = u by module] at h₂
  rw [hl', hk', show (2 : ℝ)⁻¹ • (v - u) - -((2 : ℝ)⁻¹ • (u + v)) = v by module] at h₃
  rw [← h₁, ← h₂, ← h₃]
  abel

/-- The change of a collision invariant across a multiple `(s + t) u` of a spatial momentum
transfer `u` is the sum of its changes across `s u` and `t u`, when `s` and `t` have the same
sign and there is a perpendicular transfer of the same size. -/
lemma IsCollisionInvariant.spatialTransferChange_add_smul_of_mul_nonneg
    (hq : IsCollisionInvariant c m q) (hm : m ≠ 0) {u w : EuclideanSpace ℝ (Fin d)}
    (huw : ⟪u, w⟫_ℝ = 0) (hn : ‖u‖ = ‖w‖) {s t : ℝ} (hst : 0 ≤ s * t) :
    spatialTransferChange c m q ((s + t) • u) =
      spatialTransferChange c m q (s • u) + spatialTransferChange c m q (t • u) := by
  set r := √(s * t)
  have hr : r ^ 2 = s * t := Real.sq_sqrt hst
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, huw]
  have h₁ : ⟪s • u + r • w, t • u + -(r • w)⟫_ℝ = 0 := by
    simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, huw, hwu, real_inner_self_eq_norm_sq]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hn]
    linear_combination (-‖u‖ ^ 2) * hr
  have h₂ : ⟪s • u, r • w⟫_ℝ = 0 := by
    simp [real_inner_smul_left, real_inner_smul_right, huw]
  have h₃ : ⟪t • u, -(r • w)⟫_ℝ = 0 := by
    simp [real_inner_smul_left, real_inner_smul_right, huw]
  rw [show (s + t) • u = (s • u + r • w) + (t • u + -(r • w)) by module,
    hq.spatialTransferChange_add_of_inner_eq_zero hm h₁,
    hq.spatialTransferChange_add_of_inner_eq_zero hm h₂,
    hq.spatialTransferChange_add_of_inner_eq_zero hm h₃, spatialTransferChange_neg]
  abel

/-- The change of a collision invariant across a multiple `(s + t) u` of a spatial momentum
transfer `u` is the sum of its changes across `s u` and `t u`, when there is a perpendicular
transfer of the same size. -/
lemma IsCollisionInvariant.spatialTransferChange_add_smul (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) {u w : EuclideanSpace ℝ (Fin d)} (huw : ⟪u, w⟫_ℝ = 0) (hn : ‖u‖ = ‖w‖)
    (s t : ℝ) : spatialTransferChange c m q ((s + t) • u) =
      spatialTransferChange c m q (s • u) + spatialTransferChange c m q (t • u) := by
  have key := fun {a b : ℝ} (h : 0 ≤ a * b) =>
    hq.spatialTransferChange_add_smul_of_mul_nonneg hm huw hn h
  have hneg (a : ℝ) : spatialTransferChange c m q ((-a) • u) =
      -spatialTransferChange c m q (a • u) := by
    rw [_root_.neg_smul, spatialTransferChange_neg]
  by_cases hst : 0 ≤ s * t
  · exact key hst
  by_cases ht : 0 ≤ (s + t) * (-t)
  · have h := key ht
    rw [add_neg_cancel_right, hneg] at h
    rw [h]
    abel
  · have hs : 0 ≤ (s + t) * (-s) := by
      nlinarith [mul_nonneg (sq_nonneg (s + t)) (neg_nonneg.mpr (not_le.mp hst).le)]
    have h := key hs
    rw [add_neg_cancel_comm, hneg] at h
    rw [h]
    abel

/-!

## C. Additivity in two or more space dimensions

-/

/-- The change of a collision invariant across a spatial momentum transfer is the sum of its
changes across the components of the transfer along the axes. -/
lemma IsCollisionInvariant.spatialTransferChange_eq_sum (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    spatialTransferChange c m q u =
      ∑ i, spatialTransferChange c m q (u i • EuclideanSpace.basisFun (Fin d) ℝ i) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have h (s : Finset (Fin d)) : spatialTransferChange c m q (∑ i ∈ s, u i • b i) =
      ∑ i ∈ s, spatialTransferChange c m q (u i • b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hq.spatialTransferChange_add_of_inner_eq_zero hm, ih]
      refine (inner_sum _ _ _).trans (Finset.sum_eq_zero fun j hj => ?_)
      rw [real_inner_smul_left, real_inner_smul_right,
        b.orthonormal.2 (fun (hij : i = j) => hi (hij ▸ hj)), mul_zero, mul_zero]
  conv_lhs => rw [← b.sum_repr u]
  exact h Finset.univ

/-- In two or more space dimensions, the change of a collision invariant on the mass shell of a
nonzero mass is additive in the spatial momentum transfer. -/
lemma IsCollisionInvariant.spatialTransferChange_add (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) (hd : 2 ≤ d) (u v : EuclideanSpace ℝ (Fin d)) :
    spatialTransferChange c m q (u + v) =
      spatialTransferChange c m q u + spatialTransferChange c m q v := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [hq.spatialTransferChange_eq_sum hm, hq.spatialTransferChange_eq_sum hm u,
    hq.spatialTransferChange_eq_sum hm v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, hj⟩ := exists_ne i
  rw [PiLp.add_apply]
  exact hq.spatialTransferChange_add_smul hm (b.orthonormal.2 hj.symm)
    ((b.orthonormal.1 i).trans (b.orthonormal.1 j).symm) _ _

/-- In two or more space dimensions, the change of a collision invariant across a spatial
momentum transfer, on the mass shell of a nonzero mass, as an additive map. -/
def IsCollisionInvariant.spatialTransferChangeHom (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) (hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) →+ A :=
  AddMonoidHom.mk' (spatialTransferChange c m q) (hq.spatialTransferChange_add hm hd)

@[simp]
lemma IsCollisionInvariant.spatialTransferChangeHom_apply (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) (hd : 2 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    hq.spatialTransferChangeHom hm hd u = spatialTransferChange c m q u := rfl

/-!

## D. Momentum and energy

-/

/-- In two or more space dimensions, a collision invariant minus its change across the momentum
is a collision invariant. -/
lemma IsCollisionInvariant.sub_spatialTransferChange (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) (hd : 2 ≤ d) :
    IsCollisionInvariant c m (fun p => q p - spatialTransferChange c m q p.spatialPart) :=
  hq.sub (isCollisionInvariant_addMonoidHom
    ((hq.spatialTransferChangeHom hm hd).comp (spatialCLM d).toLinearMap.toAddMonoidHom))

/-- In two or more space dimensions, a collision invariant on the mass shell of a nonzero mass is
the sum of an additive function of the momentum and a function of the energy. -/
lemma IsCollisionInvariant.exists_eq_spatialTransferChange_add (hq : IsCollisionInvariant c m q)
    (hm : m ≠ 0) (hd : 2 ≤ d) : ∃ h : ℝ → A, ∀ p ∈ (massShell c m : Set (Vector d)),
      q p = spatialTransferChange c m q p.spatialPart + h p.timeComponent := by
  set k : ℝ → Vector d := fun E =>
    Classical.epsilon fun k => k ∈ (massShell c m : Set (Vector d)) ∧ k.timeComponent = E
  refine ⟨fun E => q (k E) - spatialTransferChange c m q (k E).spatialPart, fun p hp => ?_⟩
  obtain ⟨hk, hkp⟩ : k p.timeComponent ∈ (massShell c m : Set (Vector d)) ∧
      (k p.timeComponent).timeComponent = p.timeComponent :=
    Classical.epsilon_spec (p := fun k => k ∈ (massShell c m : Set (Vector d)) ∧
      k.timeComponent = p.timeComponent) ⟨p, hp, rfl⟩
  have h := hq.sub_eq_spatialTransferChange hm hp hk hkp.symm
  rw [← spatialTransferChangeHom_apply hq hm hd, map_sub, spatialTransferChangeHom_apply,
    spatialTransferChangeHom_apply, sub_eq_iff_eq_add] at h
  rw [h]
  dsimp only
  abel

end

end Vector

end Lorentz
