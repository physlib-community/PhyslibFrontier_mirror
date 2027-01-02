/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# Computing with the Minkowski product

## i. Overview

The vector between two events is a difference of Lorentz vectors. In this module we expand the
Minkowski product of such a difference with itself. We also compute the Minkowski product with the
unit vector in the time direction, with the unit vector along an axis of space, and with a vector
in the plane of the time direction and an axis of space. Rescaling by a positive factor gives a
timelike vector the Minkowski square of any other timelike vector, and likewise for spacelike
vectors. A vector that is not spacelike and has zero
time component is zero.

A four-vector orthogonal to a nonzero four-vector `k` that is not spacelike is itself spacelike or
lightlike. It is lightlike only when it is a multiple of `k`. This is why the polarizations of a
massive or massless vector particle, which satisfy the Lorenz condition, have a Minkowski square
of definite sign once the gauge modes are removed. A multiple of `k` is orthogonal to every
four-vector orthogonal to `k`. So the gauge modes are orthogonal to all these polarizations.

The Minkowski product is linear in each of its two vectors. For the second vector this is `map_add`,
`map_sub` and `map_smul`. For the first it is Mathlib's `ContinuousLinearMap.map_add₂`,
`ContinuousLinearMap.map_sub₂` and `ContinuousLinearMap.map_smul₂`.

We then look at linear maps which change all Minkowski products by the same positive factor. A
Lorentz transformation preserves the Minkowski product of any two vectors, so its inverse acting on
one vector gives the same product as the transformation acting on the other. A dilation changes the
units of length and time, so it multiplies all Minkowski products by the same positive constant. We
show that every linear map of this kind is a Lorentz transformation combined with a dilation.

Finally we consider maps which are not assumed to be linear. A surjective map which preserves the
Minkowski interval between any two events is a Lorentz transformation followed by a translation.
These are the Poincaré transformations.

The Minkowski product of two vectors is bounded by the product of their Euclidean norms. So a
four-momentum of bounded Euclidean norm has bounded components along every four-vector.

A complex polarization vector is a complex combination of real four-vectors. Its contraction with a
four-momentum is the same combination of their Minkowski products with it. When this contraction
vanishes, the real and imaginary parts of the polarization vector are each orthogonal to the
four-momentum.

## ii. Key results

- `Lorentz.Vector.minkowskiProduct_basis_inl_self` : the unit vector in the time direction has
  Minkowski square one.
- `Lorentz.Vector.minkowskiProduct_basis_inr_self` : the unit vector along an axis of space has
  Minkowski square minus one.
- `Lorentz.Vector.minkowskiProduct_sub_sub_self` : the Minkowski product of a difference with
  itself.
- `Lorentz.Vector.minkowskiProduct_basis_add_smul_basis` : the Minkowski product with a vector
  in the plane of the time direction and an axis of space.
- `Lorentz.Vector.minkowskiProduct_basis_inl_add_basis_inr` : the Minkowski product with the sum of
  the unit vectors in the time direction and along an axis of space.
- `Lorentz.Vector.exists_pos_minkowskiProduct_smul_self_eq` : if two vectors are both timelike or
  both spacelike, then rescaling the first by a positive factor gives it the Minkowski square of the
  second.
- `Lorentz.Vector.minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero` : a four-vector
  orthogonal to a nonzero four-vector that is not spacelike is spacelike or lightlike.
- `Lorentz.Vector.minkowskiProduct_self_eq_zero_iff_of_minkowskiProduct_eq_zero` : it is lightlike
  exactly when it is a multiple of that four-vector.
- `Lorentz.Vector.minkowskiProduct_eq_zero_of_mem_span_of_minkowskiProduct_eq_zero` : a multiple
  of a four-momentum is orthogonal to every four-vector satisfying its Lorenz condition.
- `Lorentz.Vector.minkowskiProduct_inv_smul` : a Lorentz transformation moves from one vector of the
  Minkowski product to the other as its inverse.
- `Lorentz.Vector.exists_forall_eq_smul_of_minkowskiProduct_eq_mul` : a linear map which multiplies
  all Minkowski products by the same positive constant is a Lorentz transformation combined with a
  dilation.
- `Lorentz.Vector.exists_forall_eq_smul_add_of_surjective_of_minkowskiProduct_sub_sub_self_eq` :
  a surjective map which preserves the Minkowski interval between any two events is a Lorentz
  transformation followed by a translation.
- `Lorentz.Vector.abs_minkowskiProduct_le_norm_mul_norm` : the Minkowski product is at most the
  product of the Euclidean norms in absolute value.

## iii. Table of contents

- A. Products with the unit vectors
- B. Products of a vector with itself
- C. Linear maps which rescale the Minkowski product
- D. Maps which preserve the Minkowski interval
- E. A bound by the Euclidean norms
- F. Complex combinations of vectors

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.1, for the Minkowski
  product and for timelike, lightlike and spacelike vectors.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS1>. [ref: giulini2006_special_relativity]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman. Its conclusion is a Lorentz transformation combined with
  a dilation, as in section C of this module.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. Products with the unit vectors

-/

/-- The Minkowski product of the unit vector in the time direction with a vector is the time
component of the vector. -/
lemma minkowskiProduct_basis_inl_left (w : Vector d) :
    ⟪basis (Sum.inl 0), w⟫ₘ = w.timeComponent := by
  rw [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul]

/-- The unit vector in the time direction has Minkowski square one. -/
lemma minkowskiProduct_basis_inl_self :
    ⟪(basis (Sum.inl 0) : Vector d), basis (Sum.inl 0)⟫ₘ = 1 := by
  rw [minkowskiProduct_basis_inl_left, timeComponent_basis_sum_inl]

/-- The Minkowski product of the unit vector along the axis `i` of space with a vector is minus
the component of the vector along that axis. -/
lemma minkowskiProduct_basis_inr_left (i : Fin d) (w : Vector d) :
    ⟪basis (Sum.inr i), w⟫ₘ = -w.spatialPart i := by
  rw [minkowskiProduct_basis_left, minkowskiMatrix.inr_i_inr_i, neg_one_mul,
    spatialPart_apply_eq_toCoord]

/-- The unit vector along an axis of space has Minkowski square minus one. -/
lemma minkowskiProduct_basis_inr_self (i : Fin d) :
    ⟪(basis (Sum.inr i) : Vector d), basis (Sum.inr i)⟫ₘ = -1 := by
  rw [minkowskiProduct_basis_inr_left, spatialPart_apply_eq_toCoord, basis_apply, ite_eq_left rfl]

/-- The Minkowski product of a vector with the sum of the unit vector in the time direction and a
multiple of the unit vector along an axis of space. -/
lemma minkowskiProduct_basis_add_smul_basis (u : Vector d) (i : Fin d) (s : ℝ) :
    ⟪u, basis (Sum.inl 0) + s • basis (Sum.inr i)⟫ₘ = u.timeComponent - s * u.spatialPart i := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_add, timeComponent_smul,
    timeComponent_basis_sum_inl, timeComponent_basis_sum_inr, spatialPart_add, spatialPart_smul,
    spatialPart_basis_inl, spatialPart_basis_inr, zero_add, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp

/-- The Minkowski product of a vector with the sum of the unit vector in the time direction and the
unit vector along an axis `i` of space is the time component minus the component along `i`. -/
lemma minkowskiProduct_basis_inl_add_basis_inr (u : Vector d) (i : Fin d) :
    ⟪u, basis (Sum.inl 0) + basis (Sum.inr i)⟫ₘ = u.timeComponent - u.spatialPart i := by
  simpa using minkowskiProduct_basis_add_smul_basis u i 1

/-!

## B. Products of a vector with itself

-/

/-- The Minkowski product of a vector with itself does not change when the vector is reversed. -/
lemma minkowskiProduct_neg_neg (u : Vector d) : ⟪-u, -u⟫ₘ = ⟪u, u⟫ₘ := by
  rw [minkowskiProduct.map_neg₂, map_neg, neg_neg]

/-- The Minkowski product of the vector between two events with itself does not depend on the order
of the events. -/
lemma minkowskiProduct_sub_sub_self_comm (p q : Vector d) :
    ⟪p - q, p - q⟫ₘ = ⟪q - p, q - p⟫ₘ := by
  rw [← neg_sub q p, minkowskiProduct_neg_neg]

/-- The Minkowski product of a difference of vectors with itself. -/
lemma minkowskiProduct_sub_sub_self (u v : Vector d) :
    ⟪u - v, u - v⟫ₘ = ⟪u, u⟫ₘ - 2 * ⟪u, v⟫ₘ + ⟪v, v⟫ₘ := by
  rw [ContinuousLinearMap.map_sub₂, map_sub, map_sub, minkowskiProduct_symm v u]
  ring

/-- If two vectors are both timelike or both spacelike, then rescaling the first by a positive
factor gives it the Minkowski square of the second. -/
lemma exists_pos_minkowskiProduct_smul_self_eq {u v : Vector d} (h : 0 < ⟪v, v⟫ₘ / ⟪u, u⟫ₘ) :
    ∃ c : ℝ, 0 < c ∧ ⟪c • u, c • u⟫ₘ = ⟪v, v⟫ₘ :=
  ⟨√(⟪v, v⟫ₘ / ⟪u, u⟫ₘ), Real.sqrt_pos.mpr h, by
    rw [minkowskiProduct_smul_self, Real.sq_sqrt h.le,
      div_mul_cancel₀ _ fun h0 => h.ne' (by rw [h0, div_zero])]⟩

/-- A Lorentz vector that is not spacelike and has zero time component is zero. For example, a
four-momentum that is not spacelike and has no energy has no momentum either. -/
lemma eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero {u : Vector d}
    (hu : 0 ≤ ⟪u, u⟫ₘ) (h0 : u.timeComponent = 0) : u = 0 := by
  rw [minkowskiProduct_self_eq_sq_sub, h0] at hu
  exact eq_zero_of_timeComponent_of_spatialPart h0
    (norm_eq_zero.mp (by nlinarith [norm_nonneg u.spatialPart]))

/-- A nonzero Lorentz vector that is not spacelike has a nonzero time component. -/
lemma timeComponent_ne_zero_of_minkowskiProduct_self_nonneg {u : Vector d} (hu0 : u ≠ 0)
    (hu : 0 ≤ ⟪u, u⟫ₘ) : u.timeComponent ≠ 0 :=
  fun h0 => hu0 (eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero hu h0)

private lemma minkowskiProduct_self_eq_neg_sub_of_minkowskiProduct_eq_zero {k ε : Vector d}
    (hk : k.timeComponent ≠ 0) (hε : ⟪k, ε⟫ₘ = 0) :
    ⟪ε, ε⟫ₘ = -‖(ε - (ε.timeComponent / k.timeComponent) • k).spatialPart‖ ^ 2 -
      (ε.timeComponent / k.timeComponent) ^ 2 * ⟪k, k⟫ₘ := by
  set t := ε.timeComponent / k.timeComponent
  have h0 : (ε - t • k).timeComponent = 0 := by
    rw [timeComponent_sub, timeComponent_smul, div_mul_cancel₀ _ hk, sub_self]
  have h1 := minkowskiProduct_self_eq_sq_sub (ε - t • k)
  rw [h0, minkowskiProduct_sub_sub_self, minkowskiProduct_smul_self, map_smul, smul_eq_mul,
    minkowskiProduct_symm ε k, hε] at h1
  linear_combination h1

/-- A four-vector orthogonal, in the Minkowski product, to a nonzero four-vector that is not
spacelike is spacelike or lightlike. -/
lemma minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero {k ε : Vector d} (hk0 : k ≠ 0)
    (hk : 0 ≤ ⟪k, k⟫ₘ) (hε : ⟪k, ε⟫ₘ = 0) : ⟪ε, ε⟫ₘ ≤ 0 := by
  rw [minkowskiProduct_self_eq_neg_sub_of_minkowskiProduct_eq_zero
    (timeComponent_ne_zero_of_minkowskiProduct_self_nonneg hk0 hk) hε]
  nlinarith [sq_nonneg ‖(ε - (ε.timeComponent / k.timeComponent) • k).spatialPart‖,
    sq_nonneg (ε.timeComponent / k.timeComponent)]

/-- A four-vector orthogonal, in the Minkowski product, to a nonzero four-vector `k` that is not
spacelike is lightlike exactly when it is a multiple of `k`. -/
lemma minkowskiProduct_self_eq_zero_iff_of_minkowskiProduct_eq_zero {k ε : Vector d}
    (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ) (hε : ⟪k, ε⟫ₘ = 0) :
    ⟪ε, ε⟫ₘ = 0 ↔ ∃ a : ℝ, ε = a • k := by
  have hk' := timeComponent_ne_zero_of_minkowskiProduct_self_nonneg hk0 hk
  constructor
  · intro h
    set t := ε.timeComponent / k.timeComponent
    have h' := minkowskiProduct_self_eq_neg_sub_of_minkowskiProduct_eq_zero hk' hε
    rw [h] at h'
    have hs : ‖(ε - t • k).spatialPart‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(ε - t • k).spatialPart‖, mul_nonneg (sq_nonneg t) hk]
    have h0 : (ε - t • k).timeComponent = 0 := by
      rw [timeComponent_sub, timeComponent_smul, div_mul_cancel₀ _ hk', sub_self]
    exact ⟨t, sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart h0
      (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hs)))⟩
  · rintro ⟨a, rfl⟩
    rw [map_smul, smul_eq_mul] at hε
    rw [minkowskiProduct_smul_self, sq, mul_assoc, hε, mul_zero]

/-- A gauge mode, a multiple of the four-momentum `k`, is orthogonal in the Minkowski product to
every four-vector satisfying the Lorenz condition. -/
lemma minkowskiProduct_eq_zero_of_mem_span_of_minkowskiProduct_eq_zero {k ε η : Vector d}
    (hε : ε ∈ ℝ ∙ k) (hη : ⟪k, η⟫ₘ = 0) : ⟪ε, η⟫ₘ = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hε
  rw [map_smul, _root_.smul_apply, hη, _root_.smul_zero]

/-!

## C. Linear maps which rescale the Minkowski product

-/

/-- Applying the inverse of a Lorentz transformation to the second vector of a Minkowski product
gives the same product as applying the transformation to the first vector. -/
lemma minkowskiProduct_inv_smul (u v : Vector d) (Λ : LorentzGroup d) :
    ⟪u, Λ⁻¹ • v⟫ₘ = ⟪Λ • u, v⟫ₘ := by
  rw [← minkowskiProduct_invariant u (Λ⁻¹ • v) Λ, smul_inv_smul]

/-- A linear map which multiplies all Minkowski products by the same positive constant is a Lorentz
transformation combined with a dilation. -/
lemma exists_forall_eq_smul_of_minkowskiProduct_eq_mul {f : Vector d →ₗ[ℝ] Vector d} {k : ℝ}
    (hk : 0 < k) (hf : ∀ p q, ⟪f p, f q⟫ₘ = k * ⟪p, q⟫ₘ) :
    ∃ Λ : LorentzGroup d, ∀ p, f p = √k • Λ • p := by
  have hlorentz : IsLorentz ((√k)⁻¹ • f) := (isLorentz_iff _).mpr fun p q => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.map_smul₂, map_smul, hf,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hk.le,
      inv_mul_cancel₀ hk.ne', one_mul]
  refine ⟨⟨_, (isLorentz_iff_toMatrix_mem_lorentzGroup _).mp hlorentz⟩, fun p => ?_⟩
  rw [smul_eq_mulVec, ← map_apply_eq_basis_mulVec, LinearMap.smul_apply,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hk).ne']

/-!

## D. Maps which preserve the Minkowski interval

-/

/-- A surjective map which preserves the Minkowski interval between any two events is a Lorentz
transformation followed by a translation. Neither linearity nor continuity is assumed. -/
lemma exists_forall_eq_smul_add_of_surjective_of_minkowskiProduct_sub_sub_self_eq
    {f : Vector d → Vector d} (hsurj : Function.Surjective f)
    (hf : ∀ p q, ⟪f p - f q, f p - f q⟫ₘ = ⟪p - q, p - q⟫ₘ) :
    ∃ Λ : LorentzGroup d, ∀ p, f p = Λ • p + f 0 := by
  have hprod (p q : Vector d) : ⟪f p - f 0, f q - f 0⟫ₘ = ⟪p, q⟫ₘ := by
    have h := hf p q
    rw [← sub_sub_sub_cancel_right (f p) (f q) (f 0), minkowskiProduct_sub_sub_self, hf p 0,
      hf q 0, sub_zero, sub_zero, minkowskiProduct_sub_sub_self] at h
    linarith
  have heq {u v : Vector d} (h : ∀ z, ⟪u, f z - f 0⟫ₘ = ⟪v, f z - f 0⟫ₘ) : u = v := by
    rw [← sub_eq_zero]
    refine (minkowskiProduct_eq_zero_forall_iff _).mp fun y => ?_
    obtain ⟨z, hz⟩ := hsurj (y + f 0)
    rw [ContinuousLinearMap.map_sub₂, sub_eq_zero]
    simpa [hz] using h z
  let g : Vector d →ₗ[ℝ] Vector d :=
    { toFun := fun p => f p - f 0
      map_add' := fun p q => heq fun z => by
        simp only [ContinuousLinearMap.map_add₂, hprod]
      map_smul' := fun c p => heq fun z => by
        simp only [ContinuousLinearMap.map_smul₂, hprod, RingHom.id_apply] }
  obtain ⟨Λ, hΛ⟩ := exists_forall_eq_smul_of_minkowskiProduct_eq_mul (f := g) one_pos
    fun p q => (hprod p q).trans (one_mul _).symm
  refine ⟨Λ, fun p => sub_eq_iff_eq_add.mp ?_⟩
  simpa [g] using hΛ p

/-!

## E. A bound by the Euclidean norms

-/

/-- The Minkowski product of two vectors is at most the product of their Euclidean norms in
absolute value. -/
lemma abs_minkowskiProduct_le_norm_mul_norm (u v : Vector d) : |⟪u, v⟫ₘ| ≤ ‖u‖ * ‖v‖ := by
  have hu := norm_sq_eq_timeComponent_sq_add_norm_spatialPart_sq u
  have hv := norm_sq_eq_timeComponent_sq_add_norm_spatialPart_sq v
  have hi := abs_real_inner_le_norm u.spatialPart v.spatialPart
  rw [minkowskiProduct_eq_timeComponent_spatialPart]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, hu, hv]
  generalize inner ℝ u.spatialPart v.spatialPart = x at hi ⊢
  generalize u.timeComponent = a
  generalize v.timeComponent = b
  generalize ‖u.spatialPart‖ = U at hi
  generalize ‖v.spatialPart‖ = V at hi
  have hx : x ^ 2 ≤ (U * V) ^ 2 := sq_le_sq' (abs_le.1 hi).1 (abs_le.1 hi).2
  obtain ⟨h₁, h₂⟩ := abs_le.1 hi
  rcases le_total 0 (a * b) with h | h
  · nlinarith [mul_nonneg h (by linarith : 0 ≤ U * V + x), sq_nonneg (a * V - b * U)]
  · nlinarith [mul_nonneg (neg_nonneg.2 h) (by linarith : 0 ≤ U * V - x),
      sq_nonneg (a * V + b * U)]

/-!

## F. Complex combinations of vectors

-/

lemma sum_minkowskiMatrix_mul_mul_ofReal {k : Vector d} (a : ℂ) (ε : Vector d) :
    ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (a * (ε μ : ℂ)) = a * (⟪k, ε⟫ₘ : ℂ) := by
  rw [minkowskiProduct_toCoord_minkowskiMatrix]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

lemma sum_minkowskiMatrix_mul_sum_mul_ofReal {k : Vector d} {ι : Type} [Fintype ι] (a : ι → ℂ)
    (ε : ι → Vector d) :
    ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * ∑ i, a i * (ε i μ : ℂ) =
      ∑ i, a i * (⟪k, ε i⟫ₘ : ℂ) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_minkowskiMatrix_mul_mul_ofReal (a i) (ε i)

lemma minkowskiProduct_re_eq_zero {k : Vector d} {v : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) :
    ⟪k, (⟨fun μ => (v μ).re⟩ : Vector d)⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord_minkowskiMatrix]
  simpa [Complex.re_sum, Complex.re_ofReal_mul] using congrArg Complex.re hv

lemma minkowskiProduct_im_eq_zero {k : Vector d} {v : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) :
    ⟪k, (⟨fun μ => (v μ).im⟩ : Vector d)⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord_minkowskiMatrix]
  simpa [Complex.im_sum, Complex.im_ofReal_mul] using congrArg Complex.im hv

end Vector

end Lorentz
