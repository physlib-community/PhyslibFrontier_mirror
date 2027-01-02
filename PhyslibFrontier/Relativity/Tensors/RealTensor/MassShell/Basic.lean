/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import Physlib.Relativity.SpeedOfLight
public import Physlib.Relativity.Tensors.RealTensor.Velocity.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# The mass shell

## i. Overview

A free particle of mass `m` has a four-momentum `p`. Its time component is `E / c`, the energy
divided by the speed of light. Its spatial part is the momentum. Every observer measures the same
value `⟪p, p⟫ₘ = (m c)²`, and the energy is positive. These four-momenta form the mass shell, one
sheet of a hyperboloid in momentum space. For a massless particle the mass shell is the future
light cone without its tip.

Physlib's Minkowski product is mostly minus, so the mass shell has `⟪p, p⟫ₘ = (m c)²`. The
review of Bekaert and Boulanger below uses the mostly plus metric, where the same condition reads
`p² = -m²`.

The mass shells are the momentum orbits of Wigner's classification of the particles. They are the
first step towards the unitary representations of the Poincaré group. In this module we define the
mass shell and show that orthochronous Lorentz transformations map it to itself. It is a
measurable set of four-momenta. So a function given by one measurable formula on the shell and
another off it is measurable, like the standard boost from rest. For a positive
mass, the four-momenta on the mass shell are `m c` times the four-velocities. The file
`MassShell/RestMomentum/Basic.lean` shows that, for a positive mass, the mass shell is the orbit
of the four-momentum of the particle at rest.

A massive particle moves slower than light. So its light-front momentum `p⁰ + p^i` is positive
along every spatial axis `i`, where `p⁰` is the time component and `p^i` the component along the
axis. This makes the light-front boost of a massive particle defined on the whole mass shell.
In one space dimension, a four-momentum on a massive shell is fixed by its light-front momentum.
So two particles of the same positive mass can scatter elastically there only by keeping or
exchanging their four-momenta.

Negating each four-momentum preserves its Minkowski square but reverses its energy. This gives
the negative-energy shell. The restricted Lorentz group cannot connect the two energy branches,
so Wigner's classification must account for their orbits separately.
If `massShell c m` is the orbit of a four-momentum `p` under the restricted Lorentz group,
then the negative-energy shell `-(massShell c m)` is the orbit of `-p`.
Every Lorentz transformation fixes zero four-momentum, so its orbit contains only zero.
Together, this orbit and the two massless energy branches form the whole light cone.

For a timelike four-momentum, the positive Minkowski square determines a unique positive mass.
The sign of the energy selects one of the two branches of the massive shell.

Two particles have the least total energy in their centre-of-mass frame when both are at rest there.
So the Minkowski square of their total four-momentum is at least `((m + m') c)²` for particles of
masses `m` and `m'`. This is the threshold for producing the pair in a collision.

In two or more space dimensions, two particles of the same mass with any allowed energies can
scatter elastically so that one of them comes out at rest. An additive function of the
four-momentum that is continuous on a massive shell is continuous everywhere.

Many one-particle quantities are affine functions of the four-momentum on the shell, the
Minkowski product of a four-vector `a` with the four-momentum plus a constant. For a nonzero mass
in at least one space dimension, such a function is nonnegative on the whole shell exactly when
`a` lies in the causal future of the origin and the constant is at least minus `|m c|` times the
Minkowski length of `a`. Its values on the shell fix both `a` and the constant.

## ii. Key results

- `Lorentz.Vector.massShell` : the four-momenta of a free particle of mass `m` with positive energy.
- `Lorentz.Vector.timeComponent_eq_sqrt_of_mem_massShell` : the energy-momentum relation.
- `Lorentz.Vector.eq_of_mem_massShell_of_spatialPart_eq` : a four-momentum on the mass shell is
  determined by its spatial part.
- `Lorentz.Vector.exists_mem_massShell_spatialPart_eq` : for a nonzero mass, every momentum is
  the momentum of a four-momentum on the mass shell.
- `Lorentz.Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell` : a massive particle has a
  positive light-front momentum `p⁰ + p^i` along every axis `i`.
- `Lorentz.Vector.add_eq_add_iff_of_mem_massShell` : in one space dimension, elastic scattering
  of two particles of the same positive mass keeps or exchanges their four-momenta.
- `Lorentz.Vector.exists_mem_massShell_add_eq_add_of_le` : in two or more space dimensions, two
  particles of the same mass can scatter elastically so that one comes out at rest.
- `Lorentz.Vector.continuous_addMonoidHom_of_continuousOn_massShell` : an additive function of the
  four-momentum that is continuous on a massive shell is continuous.
- `Lorentz.Vector.causallyFollows_zero_of_forall_mem_massShell_minkowskiProduct_add_nonneg` : a
  four-vector whose affine function of the four-momentum is nonnegative on a massive shell lies in
  the causal future of the origin.
- `Lorentz.Vector.forall_mem_massShell_minkowskiProduct_add_nonneg_iff` : an affine function of
  the four-momentum is nonnegative on a massive shell exactly when its four-vector is causal and
  future-directed and its constant is large enough.
- `Lorentz.Vector.eq_and_eq_of_forall_mem_massShell_minkowskiProduct_add_eq` : an affine function
  of the four-momentum is fixed by its values on a massive shell.
- `Lorentz.Vector.massShell_zero_eq_futureLightConeBoundary_diff` : the massless mass shell is the
  future light cone without its tip.
- `Lorentz.Vector.sqrt_mul_sqrt_of_mem_massShell_zero` : for a massless particle, the square
  roots of the two light-front momenta along the z axis multiply to the transverse momentum.
- `Lorentz.Vector.apply_inr_eq_of_mem_massShell_zero_of_add_nonpos` : a massless particle with
  `p⁰ + p^i ≤ 0` moves along the negative direction of the axis `i`.
- `Lorentz.Vector.lorentzGroup_smul_mem_massShell_iff` : orthochronous Lorentz transformations map
  the mass shell to itself.
- `Lorentz.Vector.inv_smul_mem_velocity_of_mem_massShell` : for a positive mass, the four-momentum
  divided by `m c` is the four-velocity of the particle.
- `Lorentz.Vector.mem_neg_massShell_iff` : the negative-energy shell consists of the four-momenta
  with `⟪p, p⟫ₘ = (m c)²` and negative energy.
- `Lorentz.Vector.orbit_neg_eq_of_massShell_eq_orbit` : if the positive-energy shell is the orbit
  of `p`, the negative-energy shell is the orbit of `-p`.
- `Lorentz.Vector.minkowskiProduct_self_eq_zero_iff` :
  the light cone consists of the two massless shells and the zero orbit.
- `Lorentz.Vector.minkowskiProduct_self_pos_iff` : each timelike momentum determines a unique
  positive mass, regardless of the sign of its energy.
- `Lorentz.Vector.sq_add_mul_le_minkowskiProduct_add_self_of_mem_massShell` : the threshold for
  the total four-momentum of two particles.
- `Lorentz.Vector.minkowskiProduct_sub_self_le_sq_sub_mul_of_mem_massShell` : the bound on the
  four-momentum transferred between two particles.

## iii. Table of contents

- A. The mass shell
- B. The energy-momentum relation
- C. Massless particles
- D. Lorentz transformations
- E. Four-velocities
- F. Negative energy
- G. The zero orbit and the light cone
- H. Timelike momenta
- I. Two particles
- J. Additive functions of the four-momentum
- K. Affine functions of the four-momentum on the shell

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

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ} {p q : Vector d}

/-!

## A. The mass shell

-/

/-- The mass shell of a free particle of mass `m`: the four-momenta `p` with `⟪p, p⟫ₘ = (m c)²`
and positive energy. The time component of a four-momentum is the energy divided by the speed of
light `c`. Its spatial part is the momentum.

The mass `m` may be any real number. The set only depends on `(m c)²`, so the masses `m` and `-m`
give the same mass shell. The results on the particle at rest, in
`MassShell/RestMomentum/Basic.lean`, therefore assume `0 < m`. -/
def massShell (c : SpeedOfLight) (m : ℝ) : Set (Vector d) :=
  {p | ⟪p, p⟫ₘ = (m * c.val) ^ 2 ∧ 0 < p.timeComponent}

/-- A four-momentum is on the mass shell when `⟪p, p⟫ₘ = (m c)²` and its energy is positive. -/
lemma mem_massShell_iff :
    p ∈ massShell c m ↔ ⟪p, p⟫ₘ = (m * c.val) ^ 2 ∧ 0 < p.timeComponent :=
  Iff.rfl

/-- A mass `m` and its absolute value `|m|` give the same mass shell, since the shell only depends
on the square of the product of the mass and the speed of light `c`. -/
lemma massShell_abs (c : SpeedOfLight) (m : ℝ) :
    (massShell c |m| : Set (Vector d)) = massShell c m := by
  ext p
  rw [mem_massShell_iff, mem_massShell_iff, mul_pow, mul_pow, sq_abs]

/-- Every observer measures `(m c)²` for the Minkowski product of a four-momentum on the mass shell
with itself. -/
lemma minkowskiProduct_self_eq_of_mem_massShell (hp : p ∈ massShell c m) :
    ⟪p, p⟫ₘ = (m * c.val) ^ 2 := hp.1

/-- A four-momentum on the mass shell has positive energy. -/
lemma timeComponent_pos_of_mem_massShell (hp : p ∈ massShell c m) : 0 < p.timeComponent := hp.2

/-- A four-momentum on the mass shell is not zero. -/
lemma ne_zero_of_mem_massShell (hp : p ∈ massShell c m) : p ≠ 0 := by
  rintro rfl
  simpa using timeComponent_pos_of_mem_massShell hp

/-- The positive-energy mass shell is a measurable set of four-momenta. It is cut out by two
continuous conditions on a four-momentum: a fixed Minkowski square and a positive time component.
So a function given by a measurable formula on the shell and another off it, like the standard
boost from rest, is measurable. -/
lemma measurableSet_massShell : MeasurableSet (massShell c m : Set (Vector d)) :=
  (isClosed_eq (minkowskiProduct.continuous₂.comp (continuous_id.prodMk continuous_id))
    continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (coordCLM (Sum.inl 0)).continuous).measurableSet

/-- A four-momentum on the mass shell is in the causal future of the origin. -/
lemma causallyFollows_zero_of_mem_massShell (hp : p ∈ massShell c m) : causallyFollows 0 p :=
  causallyFollows_zero_iff.mpr ⟨(minkowskiProduct_self_eq_of_mem_massShell hp).symm ▸ sq_nonneg _,
    (timeComponent_pos_of_mem_massShell hp).le⟩

/-!

## B. The energy-momentum relation

-/

/-- The energy-momentum relation: the time component `E / c` of a four-momentum `p` on the mass
shell is `√((m c)² + ‖p.spatialPart‖²)`. -/
lemma timeComponent_eq_sqrt_of_mem_massShell (hp : p ∈ massShell c m) :
    p.timeComponent = √((m * c.val) ^ 2 + ‖p.spatialPart‖ ^ 2) := by
  rw [← minkowskiProduct_self_eq_of_mem_massShell hp, minkowskiProduct_self_eq_sq_sub,
    sub_add_cancel, Real.sqrt_sq (timeComponent_pos_of_mem_massShell hp).le]

/-- A four-momentum on the mass shell is determined by its spatial part, the momentum. -/
lemma eq_of_mem_massShell_of_spatialPart_eq (hp : p ∈ massShell c m) (hq : q ∈ massShell c m)
    (h : p.spatialPart = q.spatialPart) : p = q := by
  refine sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart ?_ ?_)
  · rw [timeComponent_sub, timeComponent_eq_sqrt_of_mem_massShell hp,
      timeComponent_eq_sqrt_of_mem_massShell hq, h, sub_self]
  · rw [spatialPart_sub, h, sub_self]

/-- A particle of nonzero mass `m` with momentum `x` and energy given by the energy-momentum
relation is on the mass shell. -/
lemma ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell (hm : m ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ofTemporalComponent √((m * c.val) ^ 2 + ‖x‖ ^ 2) + ofSpatialComponent x ∈ massShell c m := by
  have hmc : 0 < (m * c.val) ^ 2 := by have := c.pos; positivity
  rw [mem_massShell_iff, minkowskiProduct_self_eq_sq_sub,
    timeComponent_ofTemporalComponent_add_ofSpatialComponent,
    spatialPart_ofTemporalComponent_add_ofSpatialComponent, Real.sq_sqrt (by positivity),
    add_sub_cancel_right]
  exact ⟨rfl, Real.sqrt_pos.mpr (by positivity)⟩

/-- A particle of nonzero mass `m` with nonnegative time component `E` and momentum `x` satisfying
the energy-momentum relation is on the mass shell. -/
lemma ofTemporalComponent_add_ofSpatialComponent_mem_massShell_of_norm_sq (hm : m ≠ 0) {E : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hE : 0 ≤ E) (hx : ‖x‖ ^ 2 = E ^ 2 - (m * c.val) ^ 2) :
    ofTemporalComponent E + ofSpatialComponent x ∈ massShell c m := by
  have h := ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell (c := c) hm x
  rwa [hx, add_sub_cancel, Real.sqrt_sq hE] at h

/-- For a nonzero mass, every momentum is the momentum of a four-momentum on the mass shell. -/
lemma exists_mem_massShell_spatialPart_eq (hm : m ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ (massShell c m : Set (Vector d)), p.spatialPart = x :=
  ⟨_, ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell hm x,
    spatialPart_ofTemporalComponent_add_ofSpatialComponent _ x⟩

/-- Two four-momenta on the mass shell with momenta of the same size have the same energy. -/
lemma timeComponent_eq_of_mem_massShell_of_norm_eq (hp : p ∈ massShell c m)
    (hq : q ∈ massShell c m) (h : ‖p.spatialPart‖ = ‖q.spatialPart‖) :
    p.timeComponent = q.timeComponent := by
  rw [timeComponent_eq_sqrt_of_mem_massShell hp, timeComponent_eq_sqrt_of_mem_massShell hq, h]

/-- The energy divided by the speed of light of a particle on the mass shell is at least the size
of its momentum. -/
lemma norm_spatialPart_le_timeComponent_of_mem_massShell (hp : p ∈ massShell c m) :
    ‖p.spatialPart‖ ≤ p.timeComponent :=
  norm_spatialPart_le_timeComponent_of_causallyFollows (causallyFollows_zero_of_mem_massShell hp)

/-- The energy divided by the speed of light `c` of a particle of mass `m` on the mass shell is at
most the size of its momentum plus `|m c|`. -/
lemma timeComponent_le_abs_add_norm_spatialPart_of_mem_massShell (hp : p ∈ massShell c m) :
    p.timeComponent ≤ |m * c.val| + ‖p.spatialPart‖ := by
  rw [timeComponent_eq_sqrt_of_mem_massShell hp, Real.sqrt_le_left (by positivity),
    ← sq_abs (m * c.val)]
  nlinarith [abs_nonneg (m * c.val), norm_nonneg p.spatialPart]

/-- The energy-momentum relation in components. The square of the time component
`p (Sum.inl 0)` of a four-momentum `p` on the mass shell is `(m c)²` plus the sum of the squares
of its spatial components `p (Sum.inr i)`. Here `m` is the mass and `c` the speed of light. -/
lemma apply_inl_zero_sq_eq_of_mem_massShell (hp : p ∈ massShell c m) :
    p (Sum.inl 0) ^ 2 = (m * c.val) ^ 2 + ∑ i, p (Sum.inr i) ^ 2 := by
  have h := minkowskiProduct_self_eq_of_mem_massShell hp
  rw [minkowskiProduct_toCoord] at h
  simp only [sq] at h ⊢
  linarith

/-- A particle of nonzero mass `m` has a positive light-front momentum `p⁰ + p^i` along every
spatial axis `i`. Here `p⁰` is the time component `p (Sum.inl 0)` of its four-momentum `p` and
`p^i` the component `p (Sum.inr i)` along that axis. -/
lemma apply_inl_zero_add_apply_inr_pos_of_mem_massShell (hm : m ≠ 0) (hp : p ∈ massShell c m)
    (i : Fin d) : 0 < p (Sum.inl 0) + p (Sum.inr i) := by
  have hpos : 0 < p (Sum.inl 0) := timeComponent_pos_of_mem_massShell hp
  have hsq := apply_inl_zero_sq_eq_of_mem_massShell hp
  have hmc : 0 < (m * c.val) ^ 2 := by have := c.pos; positivity
  have hle : p (Sum.inr i) ^ 2 ≤ ∑ j, p (Sum.inr j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (p (Sum.inr j))) (Finset.mem_univ i)
  nlinarith

/-- In one space dimension, the sum and the difference of the time and space components of a
four-momentum on the mass shell multiply to the square of the mass times the speed of light. -/
lemma apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell {p : Vector 1}
    (hp : p ∈ massShell c m) :
    (p (Sum.inl 0) + p (Sum.inr 0)) * (p (Sum.inl 0) - p (Sum.inr 0)) = (m * c.val) ^ 2 := by
  have h := apply_inl_zero_sq_eq_of_mem_massShell hp
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  linear_combination h

/-- In one space dimension, a four-momentum on the mass shell of a positive mass is determined by
the sum of its time and space components, its light-front momentum. -/
lemma eq_of_mem_massShell_of_apply_inl_zero_add_apply_inr_eq {p k : Vector 1} (hm : 0 < m)
    (hp : p ∈ massShell c m) (hk : k ∈ massShell c m)
    (h : p (Sum.inl 0) + p (Sum.inr 0) = k (Sum.inl 0) + k (Sum.inr 0)) : p = k := by
  have hp₁ := apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell hp
  have hk₁ := apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell hk
  have hp₂ := apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 0
  have hv : p (Sum.inl 0) - p (Sum.inr 0) = k (Sum.inl 0) - k (Sum.inr 0) := by
    rw [h] at hp₁
    exact mul_left_cancel₀ (h ▸ hp₂.ne') (hp₁.trans hk₁.symm)
  ext i
  rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
  · linarith
  · linarith

/-- In one space dimension, two particles of the same positive mass can scatter elastically only
by keeping or exchanging their four-momenta. -/
lemma add_eq_add_iff_of_mem_massShell {p k p' k' : Vector 1} (hm : 0 < m)
    (hp : p ∈ massShell c m) (hk : k ∈ massShell c m) (hp' : p' ∈ massShell c m)
    (hk' : k' ∈ massShell c m) :
    p + k = p' + k' ↔ p' = p ∧ k' = k ∨ p' = k ∧ k' = p := by
  refine ⟨fun h => ?_, ?_⟩
  · have hp₁ := apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell hp
    have hk₁ := apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell hk
    have hp'₁ := apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell hp'
    have hk'₁ := apply_inl_zero_add_apply_inr_mul_sub_eq_of_mem_massShell hk'
    have hp₂ := apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 0
    have hk₂ := apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hk 0
    have h₀ := congrArg (fun v : Vector 1 => v (Sum.inl 0)) h
    have h₁ := congrArg (fun v : Vector 1 => v (Sum.inr 0)) h
    simp only [apply_add] at h₀ h₁
    set u₁ := p (Sum.inl 0) + p (Sum.inr 0)
    set u₂ := k (Sum.inl 0) + k (Sum.inr 0)
    set u₃ := p' (Sum.inl 0) + p' (Sum.inr 0)
    set u₄ := k' (Sum.inl 0) + k' (Sum.inr 0)
    set v₁ := p (Sum.inl 0) - p (Sum.inr 0)
    set v₂ := k (Sum.inl 0) - k (Sum.inr 0)
    set v₃ := p' (Sum.inl 0) - p' (Sum.inr 0)
    set v₄ := k' (Sum.inl 0) - k' (Sum.inr 0)
    have hU : u₁ + u₂ = u₃ + u₄ := by simp only [u₁, u₂, u₃, u₄]; linarith
    have hV : v₁ + v₂ = v₃ + v₄ := by simp only [v₁, v₂, v₃, v₄]; linarith
    have hμ : 0 < (m * c.val) ^ 2 := pow_pos (mul_pos hm c.pos) 2
    have hv₁ : 0 < v₁ := pos_of_mul_pos_right (hp₁ ▸ hμ) hp₂.le
    have hv₂ : 0 < v₂ := pos_of_mul_pos_right (hk₁ ▸ hμ) hk₂.le
    have hP : u₁ * u₂ = u₃ * u₄ := by
      have h' : (u₁ * u₂ - u₃ * u₄) * (v₁ + v₂) = 0 := by
        linear_combination u₂ * hp₁ + u₁ * hk₁ - u₃ * u₄ * hV - u₄ * hp'₁ - u₃ * hk'₁ +
          (m * c.val) ^ 2 * hU
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (by positivity))
    have hq : (u₃ - u₁) * (u₃ - u₂) = 0 := by linear_combination (-u₃) * hU + hP
    rcases mul_eq_zero.mp hq with h₃ | h₃
    · have he := eq_of_mem_massShell_of_apply_inl_zero_add_apply_inr_eq hm hp' hp
        (sub_eq_zero.mp h₃)
      exact Or.inl ⟨he, add_left_cancel (h.symm.trans (by rw [he]))⟩
    · have he := eq_of_mem_massShell_of_apply_inl_zero_add_apply_inr_eq hm hp' hk
        (sub_eq_zero.mp h₃)
      exact Or.inr ⟨he, add_left_cancel (h.symm.trans (by rw [he, add_comm]))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-!

## C. Massless particles

-/

/-- The mass shell of a massless particle is the future light cone without its tip. -/
lemma massShell_zero_eq_futureLightConeBoundary_diff :
    massShell (d := d) c 0 = futureLightConeBoundary 0 \ {0} := by
  ext p
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_futureLightConeBoundary_zero_iff, mem_massShell_iff,
    zero_mul, zero_pow two_ne_zero]
  refine ⟨fun h => ⟨⟨h.1, h.2.le⟩, ne_zero_of_mem_massShell (m := 0) (c := c) (by
    rwa [mem_massShell_iff, zero_mul, zero_pow two_ne_zero])⟩, fun h => ⟨h.1.1, ?_⟩⟩
  exact timeComponent_pos_of_mem_futureLightConeBoundary
    (mem_futureLightConeBoundary_zero_iff.mpr h.1) h.2

/-- For a massless particle the energy divided by the speed of light is the size of the
momentum. In components, the square of the time component `p (Sum.inl 0)` is the sum of the
squares of the spatial components `p (Sum.inr i)`. -/
lemma apply_inl_zero_sq_eq_sum_sq_of_mem_massShell_zero (hp : p ∈ massShell c 0) :
    p (Sum.inl 0) ^ 2 = ∑ i, p (Sum.inr i) ^ 2 := by
  have h := minkowskiProduct_self_eq_of_mem_massShell hp
  rw [minkowskiProduct_toCoord, zero_mul, zero_pow two_ne_zero, sub_eq_zero] at h
  simpa only [sq] using h

/-- For a massless particle, the square roots of its two light-front momenta along the z axis
multiply to the size of its momentum transverse to the z axis. -/
lemma sqrt_mul_sqrt_of_mem_massShell_zero {p : Vector 3} (hp : p ∈ massShell c 0) :
    √(p (Sum.inl 0) + p (Sum.inr 2)) * √(p (Sum.inl 0) - p (Sum.inr 2)) =
      √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) := by
  have hsh := apply_inl_zero_sq_eq_sum_sq_of_mem_massShell_zero hp
  rw [Fin.sum_univ_three] at hsh
  have hle : p (Sum.inr 2) ^ 2 ≤ p (Sum.inl 0) ^ 2 := by
    nlinarith [sq_nonneg (p (Sum.inr 0)), sq_nonneg (p (Sum.inr 1))]
  have hz := abs_le_of_sq_le_sq' hle (timeComponent_pos_of_mem_massShell hp).le
  rw [← Real.sqrt_mul (by linarith [hz.1])]
  congr 1
  linear_combination hsh

/-- A massless particle with `p (Sum.inl 0) + p (Sum.inr i) ≤ 0` moves along the negative
direction of the axis `i`. Here `p (Sum.inl 0)` is the time component of its four-momentum and
`p (Sum.inr i)` the component along that axis. That component is minus the time component, and
the other spatial components vanish. -/
lemma apply_inr_eq_of_mem_massShell_zero_of_add_nonpos (hp : p ∈ massShell c 0) {i : Fin d}
    (h : p (Sum.inl 0) + p (Sum.inr i) ≤ 0) (j : Fin d) :
    p (Sum.inr j) = if j = i then -p (Sum.inl 0) else 0 := by
  have hpos : 0 < p (Sum.inl 0) := timeComponent_pos_of_mem_massShell hp
  have hsum := apply_inl_zero_sq_eq_sum_sq_of_mem_massShell_zero hp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, p (Sum.inr j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrest : ∑ j ∈ Finset.univ.erase i, p (Sum.inr j) ^ 2 = 0 := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (by linarith : p (Sum.inr i) - p (Sum.inl 0) ≤ 0)]
  split_ifs with hj
  · subst hj
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (by linarith : p (Sum.inr j) - p (Sum.inl 0) ≤ 0)]
  · exact pow_eq_zero_iff two_ne_zero |>.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrest j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

/-!

## D. Lorentz transformations

-/

/-- An orthochronous Lorentz transformation maps the mass shell to itself: every inertial observer
whose clocks run forward sees a particle of the same mass with positive energy. -/
lemma lorentzGroup_smul_mem_massShell {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ)
    (hp : p ∈ massShell c m) : Λ • p ∈ massShell c m := by
  have h := causallyFollows_lorentzGroup_smul hΛ (causallyFollows_zero_of_mem_massShell hp)
  rw [smul_zero, causallyFollows_zero_iff] at h
  have hself : ⟪Λ • p, Λ • p⟫ₘ = (m * c.val) ^ 2 := by
    rw [minkowskiProduct_invariant, minkowskiProduct_self_eq_of_mem_massShell hp]
  refine ⟨hself, h.2.lt_of_ne' fun h0 => ne_zero_of_mem_massShell hp ?_⟩
  have hs : (Λ • p).spatialPart = 0 := by
    have hsq := sq_nonneg (m * c.val)
    rw [← hself, minkowskiProduct_self_eq_sq_sub, h0] at hsq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Λ • p).spatialPart])
  simpa [smul_zero] using congrArg (Λ⁻¹ • ·) (eq_zero_of_timeComponent_of_spatialPart h0 hs)

/-- An orthochronous Lorentz transformation maps a four-momentum to the mass shell if and only if
the four-momentum is on the mass shell. -/
lemma lorentzGroup_smul_mem_massShell_iff {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) : Λ • p ∈ massShell c m ↔ p ∈ massShell c m := by
  refine ⟨fun h => ?_, lorentzGroup_smul_mem_massShell hΛ⟩
  simpa using lorentzGroup_smul_mem_massShell (LorentzGroup.isOrthochronous_inv_iff.mpr hΛ) h

/-- The inverse of an orthochronous Lorentz transformation maps the mass shell to itself. -/
lemma inv_smul_mem_massShell {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ)
    (hp : p ∈ massShell c m) : Λ⁻¹ • p ∈ massShell c m :=
  lorentzGroup_smul_mem_massShell (LorentzGroup.isOrthochronous_inv_iff.mpr hΛ) hp

/-!

## E. Four-velocities

-/

/-- A particle of positive mass moving with the four-velocity `u` has four-momentum `m c u` on the
mass shell. -/
lemma smul_velocity_mem_massShell (hm : 0 < m) (u : Velocity d) :
    (m * c.val) • u.1 ∈ massShell c m := by
  refine ⟨?_, ?_⟩
  · rw [minkowskiProduct_smul_self, Velocity.minkowskiProduct_self_eq_one, mul_one]
  · rw [timeComponent_smul]
    exact mul_pos (mul_pos hm c.pos) (Velocity.timeComponent_pos u)

/-- For a positive mass, the four-momentum divided by `m c` is the four-velocity of the particle. -/
lemma inv_smul_mem_velocity_of_mem_massShell (hm : 0 < m) (hp : p ∈ massShell c m) :
    (m * c.val)⁻¹ • p ∈ Velocity d := by
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  refine ⟨?_, ?_⟩
  · rw [minkowskiProduct_smul_self, minkowskiProduct_self_eq_of_mem_massShell hp, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hmc.ne')]
  · rw [timeComponent_smul]
    exact mul_pos (inv_pos.mpr hmc) (timeComponent_pos_of_mem_massShell hp)

/-!

## F. Negative energy

-/

open scoped Pointwise

/-- A four-momentum `p` lies on the negative-energy shell of a particle of mass `m` exactly
when its energy is negative and `⟪p, p⟫ₘ = (m c)²`, where `c` is the speed of light. -/
lemma mem_neg_massShell_iff :
    p ∈ -(massShell c m) ↔ ⟪p, p⟫ₘ = (m * c.val) ^ 2 ∧ p.timeComponent < 0 := by
  rw [Set.mem_neg, mem_massShell_iff, ← neg_one_smul ℝ p, minkowskiProduct_smul_self,
    timeComponent_smul]
  simp

/-- If the positive-energy shell is the orbit of a four-momentum `p`, the negative-energy shell is
    the orbit of `-p`, since Lorentz transformations commute with negation. -/
lemma orbit_neg_eq_of_massShell_eq_orbit
    (h : massShell c m = MulAction.orbit (LorentzGroup.restricted d) p) :
    MulAction.orbit (LorentzGroup.restricted d) (-p) = -(massShell c m) := by
  ext q
  rw [Set.mem_neg, h]
  simp only [MulAction.mem_orbit_iff]
  apply exists_congr
  intro Λ
  rw [Subgroup.smul_def, Subgroup.smul_def, smul_neg, neg_eq_iff_eq_neg]

/-- A positive rescaling of four-momentum preserves the negative-energy condition
when the product of the mass and the speed of light changes by the same factor. -/
lemma smul_mem_neg_massShell_iff {k m' : ℝ} {c' : SpeedOfLight} (hk : 0 < k)
    (h : m' * c'.val = k * (m * c.val)) :
    k • p ∈ -(massShell c' m') ↔ p ∈ -(massShell c m) := by
  rw [mem_neg_massShell_iff, mem_neg_massShell_iff, minkowskiProduct_smul_self,
    timeComponent_smul, h, mul_pow, mul_right_inj' (pow_ne_zero 2 hk.ne'),
    ← mul_zero k, mul_lt_mul_iff_right₀ hk, mul_zero]

open Dimension UnitDependent LTMCTUnitChoices in
/-- Membership in the negative-energy shell is independent of units. -/
lemma mem_neg_massShell_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) => p.val ∈ -(massShell c m.val)) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  apply propext
  apply smul_mem_neg_massShell_iff (NNReal.coe_pos.mpr (dimScale_pos v u _))
  rw [SpeedOfLight.scaleUnit_val, mul_mul_mul_comm _ m.val, ← NNReal.coe_mul, ← map_mul]

/-!

## G. The zero orbit and the light cone

-/

/-- A four-momentum of Minkowski square zero lies on the positive- or negative-energy
massless shell or in the orbit of zero. At zero energy the spatial momentum must vanish too. -/
lemma minkowskiProduct_self_eq_zero_iff
    (c : SpeedOfLight) :
    ⟪p, p⟫ₘ = 0 ↔ p ∈ massShell c 0 ∨ p ∈ -(massShell c 0) ∨
      p ∈ MulAction.orbit (LorentzGroup.restricted d) (0 : Vector d) := by
  have hzero : (MulAction.orbit (LorentzGroup.restricted d) (0 : Vector d)).Subsingleton :=
    MulAction.subsingleton_orbit_iff_mem_fixedPoints.mpr fun Λ => smul_zero Λ.val
  rw [mem_massShell_iff, mem_neg_massShell_iff,
    hzero.eq_singleton_of_mem (MulAction.mem_orbit_self _),
    Set.mem_singleton_iff, zero_mul, zero_pow (by decide : 2 ≠ 0)]
  constructor
  · intro hp
    rcases lt_trichotomy 0 p.timeComponent with h | h | h
    · exact Or.inl ⟨hp, h⟩
    · right; right
      apply eq_zero_of_timeComponent_of_spatialPart h.symm
      simpa [minkowskiProduct_self_eq_sq_sub, ← h] using hp
    · exact Or.inr (Or.inl ⟨hp, h⟩)
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | rfl)
    · exact hp
    · exact hp
    · simp

/-!

## H. Timelike momenta

-/

/-- A timelike four-momentum lies on one of the two energy branches for a unique positive
mass. The Minkowski square fixes the mass, while the sign of the energy selects the branch. -/
lemma minkowskiProduct_self_pos_iff (c : SpeedOfLight) :
    0 < ⟪p, p⟫ₘ ↔ ∃! m : ℝ, 0 < m ∧ (p ∈ massShell c m ∨ p ∈ -(massShell c m)) := by
  simp only [mem_massShell_iff, mem_neg_massShell_iff, ← and_or_left]
  constructor
  · intro hp
    refine ⟨√⟪p, p⟫ₘ / c.val, ⟨div_pos (Real.sqrt_pos.mpr hp) c.pos, ?_, ?_⟩, ?_⟩
    · rw [div_mul_cancel₀ _ c.pos.ne', Real.sq_sqrt hp.le]
    · rcases lt_trichotomy 0 p.timeComponent with h | h | h
      · exact Or.inl h
      · rw [minkowskiProduct_self_eq_sq_sub, ← h] at hp
        nlinarith [sq_nonneg ‖p.spatialPart‖]
      · exact Or.inr h
    · rintro m ⟨hm, heq, _⟩
      rw [heq, Real.sqrt_sq (mul_pos hm c.pos).le, mul_div_cancel_right₀ _ c.pos.ne']
  · rintro ⟨m, ⟨hm, heq, _⟩, _⟩
    rw [heq]
    exact pow_pos (mul_pos hm c.pos) _

/-!

## I. Two particles

-/

/-- The Minkowski product of the four-momenta of two particles of masses `m` and `m'` is at least
`m m' c²`, where `c` is the speed of light. -/
lemma mul_mul_sq_le_minkowskiProduct_of_mem_massShell {m' : ℝ} (hp : p ∈ massShell c m)
    (hq : q ∈ massShell c m') : m * m' * c.val ^ 2 ≤ ⟪p, q⟫ₘ := by
  have h := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows
    (causallyFollows_zero_of_mem_massShell hp) (causallyFollows_zero_of_mem_massShell hq)
  rw [minkowskiProduct_self_eq_of_mem_massShell hp, minkowskiProduct_self_eq_of_mem_massShell hq,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← abs_mul] at h
  linarith [le_abs_self (m * c.val * (m' * c.val))]

/-- The Minkowski square of the total four-momentum of two particles of masses `m` and `m'` is at
least `((m + m') c)²`, where `c` is the speed of light. -/
lemma sq_add_mul_le_minkowskiProduct_add_self_of_mem_massShell {m' : ℝ} (hp : p ∈ massShell c m)
    (hq : q ∈ massShell c m') : ((m + m') * c.val) ^ 2 ≤ ⟪p + q, p + q⟫ₘ := by
  rw [minkowskiProduct_add_self, minkowskiProduct_self_eq_of_mem_massShell hp,
    minkowskiProduct_self_eq_of_mem_massShell hq]
  linarith [mul_mul_sq_le_minkowskiProduct_of_mem_massShell hp hq]

/-- The Minkowski square of the difference of the four-momenta of two particles of masses `m` and
`m'` is at most `((m - m') c)²`, where `c` is the speed of light. -/
lemma minkowskiProduct_sub_self_le_sq_sub_mul_of_mem_massShell {m' : ℝ} (hp : p ∈ massShell c m)
    (hq : q ∈ massShell c m') : ⟪p - q, p - q⟫ₘ ≤ ((m - m') * c.val) ^ 2 := by
  rw [minkowskiProduct_sub_sub_self, minkowskiProduct_self_eq_of_mem_massShell hp,
    minkowskiProduct_self_eq_of_mem_massShell hq]
  linarith [mul_mul_sq_le_minkowskiProduct_of_mem_massShell hp hq]

open InnerProductSpace in
/-- In two or more space dimensions, two particles of nonzero mass `m` with time components `x`
and `y` can scatter elastically into a particle with time component `x + y - |m c|` and a particle
at rest, where `c` is the speed of light. -/
lemma exists_mem_massShell_add_eq_add_of_le (hm : m ≠ 0) (hd : 2 ≤ d) {x y : ℝ}
    (hx : |m * c.val| ≤ x) (hy : |m * c.val| ≤ y) :
    ∃ p ∈ (massShell c m : Set (Vector d)), ∃ k ∈ (massShell c m : Set (Vector d)),
    ∃ p' ∈ (massShell c m : Set (Vector d)), ∃ k' ∈ (massShell c m : Set (Vector d)),
      p + k = p' + k' ∧ p.timeComponent = x ∧ k.timeComponent = y ∧
      p'.timeComponent = x + y - |m * c.val| ∧ k'.timeComponent = |m * c.val| ∧
      k'.spatialPart = 0 := by
  set M := |m * c.val| with hM
  have hM0 : 0 < M := abs_pos.mpr (mul_ne_zero hm c.pos.ne')
  have hshell (E : ℝ) (u : EuclideanSpace ℝ (Fin d)) (hE : 0 ≤ E) (hu : ‖u‖ ^ 2 = E ^ 2 - M ^ 2) :
      ofTemporalComponent E + ofSpatialComponent u ∈ massShell c m :=
    ofTemporalComponent_add_ofSpatialComponent_mem_massShell_of_norm_sq hm hE
      (by rw [hu, hM, sq_abs])
  rcases hx.eq_or_lt with rfl | hx'
  · have hrest := hshell M 0 hM0.le (by simp)
    have hu : ‖√(y ^ 2 - M ^ 2) • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩‖ ^ 2 =
        y ^ 2 - M ^ 2 := by
      rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1, mul_one,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by nlinarith)]
    have hk := hshell y _ (hM0.le.trans hy) hu
    exact ⟨_, hrest, _, hk, _, hk, _, hrest, add_comm _ _, by simp, by simp,
      by simp, by simp, by simp⟩
  set a := √(x ^ 2 - M ^ 2)
  have ha : a ^ 2 = x ^ 2 - M ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  set s := (x - M) * (y - M) / a
  have hs : s ^ 2 ≤ y ^ 2 - M ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), ha]
    have h₁ : (x - M) * (y - M) ≤ (x + M) * (y + M) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    linear_combination h₂
  set r := √(y ^ 2 - M ^ 2 - s ^ 2)
  have hr : r ^ 2 = y ^ 2 - M ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hs)
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  set i : Fin d := ⟨0, by omega⟩
  set j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hee : ⟪e i, e j⟫_ℝ = 0 := e.orthonormal.2 hij
  set u := a • e i
  set v := s • e i + r • e j
  have hu : ‖u‖ ^ 2 = x ^ 2 - M ^ 2 := by
    rw [norm_smul, e.orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs, ha]
  have hv : ‖v‖ ^ 2 = y ^ 2 - M ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hee, norm_smul,
      norm_smul, e.orthonormal.1, e.orthonormal.1]
    simp only [mul_zero, add_zero, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hr, add_sub_cancel]
  have huv : ⟪u, v⟫_ℝ = (x - M) * (y - M) := by
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hee, real_inner_self_eq_norm_sq, e.orthonormal.1]
    simp only [one_pow, mul_one, mul_zero, add_zero]
    exact mul_div_cancel₀ _ ha0.ne'
  have huv' : ‖u + v‖ ^ 2 = (x + y - M) ^ 2 - M ^ 2 := by
    rw [norm_add_sq_real, hu, hv, huv]
    ring
  refine ⟨_, hshell x u (by linarith) hu, _, hshell y v (by linarith) hv,
    _, hshell (x + y - M) (u + v) (by linarith) huv', _, hshell M 0 hM0.le (by simp),
    ?_, by simp, by simp, by simp, by simp, by simp⟩
  rw [add_add_add_comm, add_add_add_comm (ofTemporalComponent (x + y - M)), ← map_add,
    ← map_add, ← map_add, ← map_add, sub_add_cancel, add_zero]

/-!

## J. Additive functions of the four-momentum

-/

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]

/-- An additive function of the four-momentum that is continuous on the mass shell of a nonzero
mass is continuous in the spatial momentum. -/
lemma continuous_apply_ofSpatialComponent_of_continuousOn_massShell [IsTopologicalAddGroup A]
    (hm : m ≠ 0) (f : Vector d →+ A) (hf : ContinuousOn f (massShell c m)) :
    Continuous (fun x => f (ofSpatialComponent x)) := by
  set s : EuclideanSpace ℝ (Fin d) → Vector d := fun x =>
    ofTemporalComponent √((m * c.val) ^ 2 + ‖x‖ ^ 2) + ofSpatialComponent x with hs
  have hscont : Continuous s := by
    rw [hs]
    fun_prop
  have hfs : Continuous (fun x => f (s x)) :=
    hf.comp_continuous hscont
      (ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell hm)
  have h (x : EuclideanSpace ℝ (Fin d)) : f (ofSpatialComponent x) =
      f (s ((2 : ℝ)⁻¹ • x)) - f (s (-((2 : ℝ)⁻¹ • x))) := by
    rw [← map_sub]
    refine congrArg f ?_
    simp only [hs, norm_neg, map_neg]
    rw [add_sub_add_left_eq_sub, sub_neg_eq_add, ← map_add, ← _root_.add_smul]
    norm_num
  simp only [h]
  exact (hfs.comp (continuous_const_smul _)).sub (hfs.comp (continuous_const_smul _).neg)

/-- An additive function of the four-momentum that is continuous on the mass shell of a nonzero
mass is continuous everywhere. -/
lemma continuous_addMonoidHom_of_continuousOn_massShell [IsTopologicalAddGroup A] (hm : m ≠ 0)
    (hd : 1 ≤ d) (f : Vector d →+ A) (hf : ContinuousOn f (massShell c m)) : Continuous f := by
  set M := |m * c.val| with hM
  have hspatial := continuous_apply_ofSpatialComponent_of_continuousOn_massShell hm f hf
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  set k : ℝ → EuclideanSpace ℝ (Fin d) := fun E => √(E ^ 2 - M ^ 2) • e ⟨0, hd⟩ with hk
  have hkcont : Continuous k := by
    rw [hk]
    fun_prop
  have hshell : Set.MapsTo (fun E => ofTemporalComponent E + ofSpatialComponent (k E))
      (Set.Ici M) (massShell c m) := by
    intro E hE
    refine ofTemporalComponent_add_ofSpatialComponent_mem_massShell_of_norm_sq hm
      ((abs_nonneg _).trans hE) ?_
    have hle : M ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [hk, norm_smul, e.orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr hle), hM, sq_abs]
  set g : ℝ →+ A := f.comp (ofTemporalComponent (d := d)).toLinearMap.toAddMonoidHom
  have hg : ContinuousOn g (Set.Ici M) := by
    have hγ : Continuous (fun E => ofTemporalComponent E + ofSpatialComponent (k E)) := by
      fun_prop
    refine ((hf.comp hγ.continuousOn hshell).sub
      (hspatial.comp hkcont).continuousOn).congr fun E _ => ?_
    simp only [Pi.sub_apply, Function.comp_apply, map_add, add_sub_cancel_right]
    rfl
  have hg0 : Continuous g := by
    refine continuous_of_continuousAt_zero g ?_
    have h₁ : ContinuousAt g (0 + (M + 1)) := by
      rw [zero_add]
      exact hg.continuousAt (Ici_mem_nhds (lt_add_one M))
    have h₂ : ContinuousAt (fun t => g (t + (M + 1)) - g (M + 1)) 0 :=
      (h₁.comp (f := fun t => t + (M + 1)) (by fun_prop)).sub continuousAt_const
    simpa only [map_add, add_sub_cancel_right] using h₂
  have hdec (p : Vector d) :
      p = ofTemporalComponent p.timeComponent + ofSpatialComponent p.spatialPart := by
    refine sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart ?_ ?_)
    · simp
    · simp [spatialPart_sub]
  have hfp : (f : Vector d → A) = fun p =>
      g (temporalCLM d p) + f (ofSpatialComponent (spatialCLM d p)) := by
    funext p
    conv_lhs => rw [hdec p, map_add]
    rfl
  rw [hfp]
  exact (hg0.comp (temporalCLM d).continuous).add (hspatial.comp (spatialCLM d).continuous)

/-!

## K. Affine functions of the four-momentum on the shell

-/

variable {a a' : Vector d} {b b' : ℝ}

open InnerProductSpace in
/-- For a nonzero mass in at least one space dimension and any momentum size, the mass shell has a
four-momentum with momentum of this size along the spatial part of a given four-vector. -/
lemma exists_mem_massShell_minkowskiProduct_eq (hm : m ≠ 0) (hd : 1 ≤ d) (a : Vector d) {t : ℝ}
    (ht : 0 ≤ t) : ∃ p ∈ (massShell c m : Set (Vector d)), ‖p.spatialPart‖ = t ∧
      ⟪a, p⟫ₘ = a.timeComponent * p.timeComponent - t * ‖a.spatialPart‖ := by
  obtain ⟨u, hu, hau⟩ : ∃ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ = 1 ∧ ⟪a.spatialPart, u⟫_ℝ = ‖a.spatialPart‖ := by
    by_cases ha : a.spatialPart = 0
    · exact ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩,
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _, by simp [ha]⟩
    · have hn : ‖a.spatialPart‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      refine ⟨‖a.spatialPart‖⁻¹ • a.spatialPart, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
  refine ⟨_, ofTemporalComponent_sqrt_add_ofSpatialComponent_mem_massShell (c := c) hm (t • u),
    ?_, ?_⟩
  · rw [spatialPart_ofTemporalComponent_add_ofSpatialComponent, norm_smul, hu, mul_one,
      Real.norm_of_nonneg ht]
  · rw [minkowskiProduct_eq_timeComponent_spatialPart,
      spatialPart_ofTemporalComponent_add_ofSpatialComponent, real_inner_smul_right, hau]

/-- For a nonzero mass in at least one space dimension, a four-vector whose Minkowski product with
every four-momentum on the mass shell, plus a fixed constant, is nonnegative lies in the causal
future of the origin. -/
lemma causallyFollows_zero_of_forall_mem_massShell_minkowskiProduct_add_nonneg (hm : m ≠ 0)
    (hd : 1 ≤ d) (h : ∀ p ∈ massShell c m, 0 ≤ ⟪a, p⟫ₘ + b) : causallyFollows 0 a := by
  have hle : ‖a.spatialPart‖ ≤ a.timeComponent := by
    by_contra hlt
    set δ := ‖a.spatialPart‖ - a.timeComponent
    have hδ : 0 < δ := sub_pos.mpr (not_le.mp hlt)
    set t := (|a.timeComponent| * |m * c.val| + |b| + 1) / δ
    have ht : 0 ≤ t := div_nonneg (by positivity) hδ.le
    obtain ⟨p, hp, hpt, hap⟩ := exists_mem_massShell_minkowskiProduct_eq (c := c) hm hd a ht
    have hE₁ := norm_spatialPart_le_timeComponent_of_mem_massShell hp
    have hE₂ := timeComponent_le_abs_add_norm_spatialPart_of_mem_massShell hp
    rw [hpt] at hE₁ hE₂
    have hE : a.timeComponent * p.timeComponent ≤
        |a.timeComponent| * |m * c.val| + a.timeComponent * t := by
      rcases le_or_gt 0 a.timeComponent with h0 | h0
      · rw [abs_of_nonneg h0]
        nlinarith
      · nlinarith [abs_nonneg a.timeComponent, abs_nonneg (m * c.val)]
    have hδt : δ * t = |a.timeComponent| * |m * c.val| + |b| + 1 := mul_div_cancel₀ _ hδ.ne'
    have := h p hp
    linarith [le_abs_self b]
  refine causallyFollows_zero_iff.mpr ⟨?_, (norm_nonneg _).trans hle⟩
  rw [minkowskiProduct_self_eq_sq_sub]
  nlinarith [norm_nonneg a.spatialPart]

/-- The Minkowski product of a four-vector in the causal future of the origin with a four-momentum
on the mass shell of mass `m` is at least `|m c|` times the Minkowski length of the four-vector,
where `c` is the speed of light. -/
lemma sqrt_mul_le_minkowskiProduct_of_mem_massShell (ha : causallyFollows 0 a)
    (hp : p ∈ massShell c m) : √⟪a, a⟫ₘ * |m * c.val| ≤ ⟪a, p⟫ₘ := by
  have h := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows ha
    (causallyFollows_zero_of_mem_massShell hp)
  rwa [minkowskiProduct_self_eq_of_mem_massShell hp, Real.sqrt_sq_eq_abs] at h

/-- For a nonzero mass, the mass shell contains the four-momentum pointing along any
future-directed timelike four-vector. -/
lemma div_sqrt_smul_mem_massShell (hm : m ≠ 0) (ha : causallyFollows 0 a) (hpos : 0 < ⟪a, a⟫ₘ) :
    (|m * c.val| / √⟪a, a⟫ₘ) • a ∈ massShell c m := by
  have hs : 0 < √⟪a, a⟫ₘ := Real.sqrt_pos.mpr hpos
  have hM : 0 < |m * c.val| := abs_pos.mpr (mul_ne_zero hm c.pos.ne')
  have ht : 0 < a.timeComponent := by
    refine (causallyFollows_zero_iff.mp ha).2.lt_of_ne' fun h0 => ?_
    rw [minkowskiProduct_self_eq_sq_sub, h0] at hpos
    nlinarith [norm_nonneg a.spatialPart]
  refine mem_massShell_iff.mpr ⟨?_, ?_⟩
  · rw [minkowskiProduct_smul_self, div_pow, Real.sq_sqrt hpos.le, sq_abs]
    field_simp
  · rw [timeComponent_smul]
    positivity

/-- For a nonzero mass in at least one space dimension, the Minkowski product of a future-directed
lightlike four-vector with four-momenta on the mass shell comes arbitrarily close to zero. -/
lemma exists_mem_massShell_minkowskiProduct_lt_of_minkowskiProduct_self_eq_zero (hm : m ≠ 0)
    (hd : 1 ≤ d) (ha : causallyFollows 0 a) (hzero : ⟪a, a⟫ₘ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ (massShell c m : Set (Vector d)), ⟪a, p⟫ₘ < ε := by
  have hα0 := (causallyFollows_zero_iff.mp ha).2
  have hα : ‖a.spatialPart‖ = a.timeComponent := by
    have h' := hzero
    rw [minkowskiProduct_self_eq_sq_sub] at h'
    nlinarith [norm_nonneg a.spatialPart, norm_spatialPart_le_timeComponent_of_causallyFollows ha]
  set t := (a.timeComponent * (m * c.val) ^ 2 + 1) / ε
  have ht : 0 ≤ t := div_nonneg (add_nonneg (mul_nonneg hα0 (sq_nonneg _)) zero_le_one) hε.le
  obtain ⟨p, hp, hpt, hap⟩ := exists_mem_massShell_minkowskiProduct_eq (c := c) hm hd a ht
  refine ⟨p, hp, ?_⟩
  by_contra hlt
  have hle : 0 ≤ ⟪a, p⟫ₘ + -ε := by linarith [not_lt.mp hlt]
  have hE := minkowskiProduct_self_eq_of_mem_massShell hp
  rw [minkowskiProduct_self_eq_sq_sub, hpt] at hE
  have hE₁ := norm_spatialPart_le_timeComponent_of_mem_massShell hp
  rw [hpt] at hE₁
  have hεt : ε * t = a.timeComponent * (m * c.val) ^ 2 + 1 := mul_div_cancel₀ _ hε.ne'
  rw [hap, hα] at hle
  nlinarith [mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hE₁)) (ht.trans hE₁),
    mul_le_mul_of_nonneg_left hle ht]

/-- For a nonzero mass in at least one space dimension, the Minkowski product of a four-vector
with the four-momentum, plus a constant, is nonnegative on the whole mass shell exactly when the
four-vector lies in the causal future of the origin and the constant is at least minus `|m c|`
times its Minkowski length, where `m` is the mass and `c` the speed of light. -/
lemma forall_mem_massShell_minkowskiProduct_add_nonneg_iff (hm : m ≠ 0) (hd : 1 ≤ d) :
    (∀ p ∈ massShell c m, 0 ≤ ⟪a, p⟫ₘ + b) ↔
      causallyFollows 0 a ∧ 0 ≤ √⟪a, a⟫ₘ * |m * c.val| + b := by
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ p hp => by
    linarith [sqrt_mul_le_minkowskiProduct_of_mem_massShell ha hp]⟩
  have ha := causallyFollows_zero_of_forall_mem_massShell_minkowskiProduct_add_nonneg hm hd h
  refine ⟨ha, ?_⟩
  have haa := (causallyFollows_zero_iff.mp ha).1
  rcases haa.lt_or_eq with hpos | hzero
  · have hs : 0 < √⟪a, a⟫ₘ := Real.sqrt_pos.mpr hpos
    have hval : ⟪a, (|m * c.val| / √⟪a, a⟫ₘ) • a⟫ₘ = √⟪a, a⟫ₘ * |m * c.val| := by
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hs.ne']
      linear_combination (-|m * c.val|) * Real.mul_self_sqrt haa
    simpa only [hval] using h _ (div_sqrt_smul_mem_massShell (c := c) hm ha hpos)
  · rw [← hzero, Real.sqrt_zero, zero_mul, zero_add]
    by_contra hb
    obtain ⟨p, hp, hlt⟩ := exists_mem_massShell_minkowskiProduct_lt_of_minkowskiProduct_self_eq_zero
      (c := c) hm hd ha hzero.symm (ε := -b) (by linarith)
    linarith [h p hp]

/-- For a nonzero mass in at least one space dimension, the four-vector and the constant of an
affine function of the four-momentum are fixed by its values on the mass shell. -/
lemma eq_and_eq_of_forall_mem_massShell_minkowskiProduct_add_eq (hm : m ≠ 0) (hd : 1 ≤ d)
    (h : ∀ p ∈ massShell c m, ⟪a, p⟫ₘ + b = ⟪a', p⟫ₘ + b') : a = a' ∧ b = b' := by
  have hsub (p : Vector d) : ⟪a - a', p⟫ₘ = ⟪a, p⟫ₘ - ⟪a', p⟫ₘ := by
    rw [ContinuousLinearMap.map_sub₂]
  have h₁ := causallyFollows_zero_of_forall_mem_massShell_minkowskiProduct_add_nonneg
    (a := a - a') (b := b - b') hm hd fun p hp => by linarith [h p hp, hsub p]
  have h₂ := causallyFollows_zero_of_forall_mem_massShell_minkowskiProduct_add_nonneg
    (a := a' - a) (b := b' - b) hm hd fun p hp => by
      rw [← neg_sub, ContinuousLinearMap.map_neg₂]
      linarith [h p hp, hsub p]
  have ht₁ := norm_spatialPart_le_timeComponent_of_causallyFollows h₁
  have ht₂ := norm_spatialPart_le_timeComponent_of_causallyFollows h₂
  rw [timeComponent_sub, spatialPart_sub, norm_sub_rev] at ht₂
  rw [timeComponent_sub, spatialPart_sub] at ht₁
  have he : a - a' = 0 := eq_zero_of_timeComponent_of_spatialPart
    (by
      rw [timeComponent_sub]
      linarith [norm_nonneg (a.spatialPart - a'.spatialPart)])
    (by
      rw [spatialPart_sub, ← norm_eq_zero]
      linarith [norm_nonneg (a.spatialPart - a'.spatialPart)])
  have ha : a = a' := sub_eq_zero.mp he
  refine ⟨ha, ?_⟩
  obtain ⟨p, hp, -⟩ :=
    exists_mem_massShell_spatialPart_eq (c := c) hm (0 : EuclideanSpace ℝ (Fin d))
  have := h p hp
  rw [ha] at this
  linarith

end Vector

end Lorentz
