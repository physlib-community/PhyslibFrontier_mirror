/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Instances.RealVectorSpace
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.IsCollisionInvariant.Additive
/-!

# Continuous collision invariants are linear in the four-momentum

## i. Overview

In two or more space dimensions, and for a nonzero mass, a collision invariant on the mass shell
is an additive function of the four-momentum plus a constant. An additive function need not be
linear. We show that it is linear when the collision invariant is continuous on the mass shell.
So the continuous collision invariants are exactly the linear functions of the four-momentum plus
a constant. A real one has the form `⟪a, p⟫ₘ + b` for a fixed four-vector `a` and number `b`.

This is the step of the Coleman–Mandula theorem which shows that a conserved one-particle charge
is a combination of the momentum and a constant.

## ii. Key results

- `Lorentz.Vector.isCollisionInvariant_iff_exists_eq_continuousLinearMap_add_const` : the
  continuous collision invariants are the linear functions of the four-momentum plus a constant.
- `Lorentz.Vector.isCollisionInvariant_iff_exists_eq_minkowskiProduct_add_const` : the real
  continuous collision invariants are the Minkowski products with a four-vector plus a constant.
- `Lorentz.Vector.IsCollisionInvariant.exists_eq_sum_mul_add` : a complex continuous collision
  invariant is a combination of the components of the four-momentum plus a constant.

## iii. Table of contents

- A. Continuous collision invariants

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

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] {q : Vector d → A}

/-!

## A. Continuous collision invariants

-/

/-- In two or more space dimensions, a one-particle quantity continuous on the mass shell of a
nonzero mass is a collision invariant exactly when it is there a linear function of the
four-momentum plus a constant. -/
lemma isCollisionInvariant_iff_exists_eq_continuousLinearMap_add_const [Module ℝ A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] (hm : m ≠ 0) (hd : 2 ≤ d)
    (hc : ContinuousOn q (massShell c m)) :
    IsCollisionInvariant c m q ↔ ∃ f : Vector d →L[ℝ] A, ∃ b : A,
      ∀ p ∈ (massShell c m : Set (Vector d)), q p = f p + b := by
  rw [isCollisionInvariant_iff_exists_eq_addMonoidHom_add_const hm hd]
  constructor
  · rintro ⟨f, b, h⟩
    have hf : ContinuousOn f (massShell c m) :=
      (hc.sub (continuousOn_const (c := b))).congr fun p hp => by
        rw [Pi.sub_apply, h p hp, add_sub_cancel_right]
    have hfc := continuous_addMonoidHom_of_continuousOn_massShell hm (one_le_two.trans hd) f hf
    exact ⟨f.toRealLinearMap hfc, b, h⟩
  · rintro ⟨f, b, h⟩
    exact ⟨f.toLinearMap.toAddMonoidHom, b, h⟩

/-- In two or more space dimensions, a real one-particle quantity continuous on the mass shell of
a nonzero mass is a collision invariant exactly when it is there the Minkowski product of the
four-momentum with a fixed four-vector, plus a constant. -/
lemma isCollisionInvariant_iff_exists_eq_minkowskiProduct_add_const {q : Vector d → ℝ}
    (hm : m ≠ 0) (hd : 2 ≤ d) (hc : ContinuousOn q (massShell c m)) :
    IsCollisionInvariant c m q ↔ ∃ a : Vector d, ∃ b : ℝ,
      ∀ p ∈ (massShell c m : Set (Vector d)), q p = ⟪a, p⟫ₘ + b := by
  constructor
  · intro hq
    obtain ⟨f, b, h⟩ :=
      (isCollisionInvariant_iff_exists_eq_continuousLinearMap_add_const hm hd hc).mp hq
    refine ⟨∑ μ, (minkowskiMatrix μ μ * f (basis μ)) • basis μ, b, fun p hp => ?_⟩
    rw [h p hp]
    congr 1
    conv_lhs => rw [← basis.sum_repr p]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, minkowskiProduct_basis_left,
      basis_repr_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hη : minkowskiMatrix μ μ * minkowskiMatrix μ μ = (1 : ℝ) := by
      rcases μ with μ | μ <;> simp [minkowskiMatrix.inr_i_inr_i]
    linear_combination (-(p μ * f (basis μ))) * hη
  · rintro ⟨a, b, h⟩
    exact (isCollisionInvariant_minkowskiProduct_add_const a b).congr fun p hp => (h p hp).symm

/-- In two or more space dimensions, a complex collision invariant continuous on the mass shell of
a nonzero mass is there a combination of the components of the four-momentum plus a constant. -/
lemma IsCollisionInvariant.exists_eq_sum_mul_add {q : Vector d → ℂ}
    (hq : IsCollisionInvariant c m q) (hm : m ≠ 0) (hd : 2 ≤ d)
    (hc : ContinuousOn q (massShell c m)) :
    ∃ a : Fin 1 ⊕ Fin d → ℂ, ∃ z : ℂ,
      ∀ p ∈ (massShell c m : Set (Vector d)), q p = ∑ μ, a μ * (p μ : ℂ) + z := by
  obtain ⟨f, z, hf⟩ :=
    (isCollisionInvariant_iff_exists_eq_continuousLinearMap_add_const hm hd hc).mp hq
  refine ⟨fun μ => f (basis μ), z, fun p hp => ?_⟩
  rw [hf p hp]
  congr 1
  conv_lhs => rw [← basis.sum_repr p]
  simp only [map_sum, map_smul, basis_repr_apply, Complex.real_smul, mul_comm]

end Vector

end Lorentz
