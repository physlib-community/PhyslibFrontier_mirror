/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.CenterOfMassMomentum
/-!

# Collision invariants on a mass shell

## i. Overview

In elastic scattering of two particles of the same mass `m`, the incoming four-momenta `p` and
`k` and the outgoing four-momenta `p'` and `k'` all lie on the mass shell, and `p + k = p' + k'`.
A one-particle quantity `q` is a collision invariant when the total `q p + q k` of the incoming
pair always equals the total `q p' + q k'` of the outgoing pair.

The constants and the Minkowski products with a fixed four-vector are collision invariants, and
so are their sums. In the Coleman–Mandula theorem, a symmetry commuting with the momentum
operators acts on a one-particle state of sharp momentum `p` as a number `b p`, when `p` carries
a single state. If the symmetry commutes with scattering, `b` is a collision invariant. The
theorem then needs the converse. In two or more space dimensions, a continuous collision
invariant is a linear function of the four-momentum plus a constant. This converse is proved for
a nonzero mass in the files `SpatialTransferChange.lean`, `Additive.lean` and `Linear.lean` of the
folder `MassShell/IsCollisionInvariant/`.

In one space dimension the converse fails. There, two particles of equal positive mass can
scatter elastically only by keeping or exchanging their four-momenta. So every function of the
four-momentum is a collision invariant, and the Coleman–Mandula theorem does not hold. In two or
more space dimensions the particles can scatter through any angle, and the square of a
momentum component is not a collision invariant.

## ii. Key results

- `Lorentz.Vector.IsCollisionInvariant` : a one-particle quantity conserved in every elastic
  scattering of two particles on a mass shell.
- `Lorentz.Vector.isCollisionInvariant_minkowskiProduct_add_const` : the Minkowski product with
  a fixed four-vector, plus a constant, is a collision invariant.
- `Lorentz.Vector.IsCollisionInvariant.comp_lorentzGroup_smul` : a collision invariant seen by
  another inertial observer is a collision invariant.
- `Lorentz.Vector.IsCollisionInvariant.sub_eq_sub` : the change of a collision invariant between
  two four-momenta depends only on their difference.
- `Lorentz.Vector.isCollisionInvariant_of_vector_one` : in one space dimension, every
  one-particle quantity is a collision invariant.
- `Lorentz.Vector.not_isCollisionInvariant_apply_inr_sq` : in two or more space dimensions, the
  square of a momentum component is not a collision invariant.

## iii. Table of contents

- A. Collision invariants
- B. Linear functions of the four-momentum
- C. Lorentz transformations and momentum transfer
- D. One space dimension
- E. Two or more space dimensions

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum in elastic scattering
  [ref: mandula2015_scholarpedia].
* Wikipedia, Coleman–Mandula theorem, section Limitations, subsection Low dimensions, the
  scattering in one space dimension.
  <https://en.wikipedia.org/wiki/Coleman%E2%80%93Mandula_theorem#Low_dimensions>.
  [ref: wikipedia_coleman_mandula_theorem]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}
variable {A : Type*} [AddCommGroup A] {q r : Vector d → A}

/-!

## A. Collision invariants

-/

/-- A one-particle quantity `q` is a collision invariant on the mass shell of mass `m` when it is
conserved in every elastic scattering of two particles on this shell. For incoming four-momenta
`p` and `k` and outgoing four-momenta `p'` and `k'` with `p + k = p' + k'`, the totals
`q p + q k` and `q p' + q k'` are equal. -/
def IsCollisionInvariant (c : SpeedOfLight) (m : ℝ) (q : Vector d → A) : Prop :=
  ∀ ⦃p k p' k' : Vector d⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
    k' ∈ massShell c m → p + k = p' + k' → q p + q k = q p' + q k'

lemma isCollisionInvariant_iff : IsCollisionInvariant c m q ↔
    ∀ ⦃p k p' k' : Vector d⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → q p + q k = q p' + q k' := Iff.rfl

/-- A quantity taking the same value on every particle is a collision invariant. -/
lemma isCollisionInvariant_const (a : A) : IsCollisionInvariant c m (fun _ : Vector d => a) :=
  fun _ _ _ _ _ _ _ _ _ => rfl

/-- Whether a quantity is a collision invariant depends only on its values on the mass shell. -/
lemma IsCollisionInvariant.congr (hq : IsCollisionInvariant c m q)
    (h : Set.EqOn q r (massShell c m)) : IsCollisionInvariant c m r := by
  intro p k p' k' hp hk hp' hk' hpk
  rw [← h hp, ← h hk, ← h hp', ← h hk']
  exact hq hp hk hp' hk' hpk

/-- The sum of two collision invariants is a collision invariant. -/
lemma IsCollisionInvariant.add (hq : IsCollisionInvariant c m q)
    (hr : IsCollisionInvariant c m r) : IsCollisionInvariant c m (q + r) := by
  intro p k p' k' hp hk hp' hk' h
  simp only [Pi.add_apply]
  rw [add_add_add_comm, hq hp hk hp' hk' h, hr hp hk hp' hk' h, add_add_add_comm]

/-- The negative of a collision invariant is a collision invariant. -/
lemma IsCollisionInvariant.neg (hq : IsCollisionInvariant c m q) :
    IsCollisionInvariant c m (-q) := by
  intro p k p' k' hp hk hp' hk' h
  simp only [Pi.neg_apply]
  rw [← neg_add, hq hp hk hp' hk' h, neg_add]

/-- The difference of two collision invariants is a collision invariant. -/
lemma IsCollisionInvariant.sub (hq : IsCollisionInvariant c m q)
    (hr : IsCollisionInvariant c m r) : IsCollisionInvariant c m (q - r) := by
  rw [sub_eq_add_neg]
  exact hq.add hr.neg

/-- A multiple of a collision invariant is a collision invariant. -/
lemma IsCollisionInvariant.smul {R : Type*} [Semiring R] [Module R A] (a : R)
    (hq : IsCollisionInvariant c m q) : IsCollisionInvariant c m (a • q) := by
  intro p k p' k' hp hk hp' hk' h
  simp only [Pi.smul_apply]
  rw [← _root_.smul_add, hq hp hk hp' hk' h, _root_.smul_add]

/-- The sum of a collision invariant and a constant is a collision invariant. -/
lemma IsCollisionInvariant.add_const (hq : IsCollisionInvariant c m q) (a : A) :
    IsCollisionInvariant c m (fun p => q p + a) :=
  hq.add (isCollisionInvariant_const a)

/-- An additive function of a collision invariant, such as its real part, is a collision
invariant. -/
lemma IsCollisionInvariant.comp_addMonoidHom {B : Type*} [AddCommGroup B]
    (hq : IsCollisionInvariant c m q) (f : A →+ B) : IsCollisionInvariant c m (f ∘ q) := by
  intro p k p' k' hp hk hp' hk' h
  simp only [Function.comp_apply, ← map_add, hq hp hk hp' hk' h]

/-!

## B. Linear functions of the four-momentum

-/

/-- A one-particle quantity that adds up over the four-momenta of any two particles is a
collision invariant. -/
lemma isCollisionInvariant_addMonoidHom (f : Vector d →+ A) : IsCollisionInvariant c m f := by
  intro p k p' k' _ _ _ _ h
  rw [← map_add, h, map_add]

/-- The Minkowski product with a fixed four-vector, plus a constant, is a collision invariant. -/
lemma isCollisionInvariant_minkowskiProduct_add_const (a : Vector d) (b : ℝ) :
    IsCollisionInvariant c m (fun p => ⟪a, p⟫ₘ + b) :=
  (isCollisionInvariant_addMonoidHom (minkowskiProduct a).toLinearMap.toAddMonoidHom).add_const b

/-!

## C. Lorentz transformations and momentum transfer

-/

/-- A collision invariant seen by another inertial observer, moving forward in time, is a
collision invariant. -/
lemma IsCollisionInvariant.comp_lorentzGroup_smul (hq : IsCollisionInvariant c m q)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) :
    IsCollisionInvariant c m (fun p => q (Λ • p)) := by
  intro p k p' k' hp hk hp' hk' h
  refine hq ((lorentzGroup_smul_mem_massShell_iff hΛ).mpr hp)
    ((lorentzGroup_smul_mem_massShell_iff hΛ).mpr hk)
    ((lorentzGroup_smul_mem_massShell_iff hΛ).mpr hp')
    ((lorentzGroup_smul_mem_massShell_iff hΛ).mpr hk') ?_
  rw [← smul_add, h, smul_add]

/-- The change of a collision invariant between two four-momenta on the mass shell depends only
on the four-momentum transferred. -/
lemma IsCollisionInvariant.sub_eq_sub (hq : IsCollisionInvariant c m q) {p k p' k' : Vector d}
    (hp : p ∈ massShell c m) (hk : k ∈ massShell c m) (hp' : p' ∈ massShell c m)
    (hk' : k' ∈ massShell c m) (h : p - k = p' - k') : q p - q k = q p' - q k' := by
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  exact hq hp hk' hp' hk h

/-!

## D. One space dimension

-/

/-- In one space dimension, every one-particle quantity is conserved in elastic scattering of two
particles of the same positive mass. -/
lemma isCollisionInvariant_of_vector_one (hm : 0 < m) (q : Vector 1 → A) :
    IsCollisionInvariant c m q := by
  intro p k p' k' hp hk hp' hk' h
  rcases (add_eq_add_iff_of_mem_massShell hm hp hk hp' hk').mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

/-!

## E. Two or more space dimensions

-/

/-- In two or more space dimensions, the square of a momentum component is not conserved in
elastic scattering of two particles of the same positive mass. -/
lemma not_isCollisionInvariant_apply_inr_sq (hm : 0 < m) {i j : Fin d} (hij : i ≠ j) :
    ¬ IsCollisionInvariant c m (fun p : Vector d => p (Sum.inr i) ^ 2) := by
  intro hq
  have hw : (m + m) * c.val ≤ 3 * m * c.val := by nlinarith [c.pos]
  have h := hq (centerOfMassMomentum_mem_massShell i hm hm hw)
    (sub_centerOfMassMomentum_mem_massShell i hm hm hw)
    (centerOfMassMomentum_mem_massShell j hm hm hw)
    (sub_centerOfMassMomentum_mem_massShell j hm hm hw) (by rw [add_sub_cancel, add_sub_cancel])
  have hmc := mul_pos hm c.pos
  have hE : centerOfMassTimeComponent c m m (3 * m * c.val) ^ 2 - (m * c.val) ^ 2 =
      5 / 4 * (m * c.val) ^ 2 := by
    rw [centerOfMassTimeComponent_self c m (by have := c.pos; positivity)]
    ring
  simp only [apply_sub, apply_smul, basis_apply, reduceCtorEq, ite_false, mul_zero, zero_sub,
    neg_sq, centerOfMassMomentum_apply_inr_self, centerOfMassMomentum_apply_inr_of_ne hij.symm,
    hE] at h
  rw [Real.sq_sqrt (by positivity)] at h
  nlinarith

end Vector

end Lorentz
