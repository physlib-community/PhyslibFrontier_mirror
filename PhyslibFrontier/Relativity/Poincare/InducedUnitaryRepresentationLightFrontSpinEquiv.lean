/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationEquiv
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationLightFrontSpin
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpin
/-!

# Canonical and light-front spin describe the same particle

## i. Overview

The spin of a moving massive particle depends on the standard Lorentz transformations that bring
it from rest. The pure boosts `Lorentz.ISL2C.standardBoost` give the canonical spin, used in
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`. The light-front boosts
`Lorentz.ISL2C.massiveLightFrontBoost` give the light-front spin, used in
`Lorentz.ISL2C.inducedUnitaryRepresentationLightFrontSpin`. At each four-momentum `k` the two
boosts differ by a rotation in the little group of the rest momentum. This is the Melosh rotation.
It is the lifted little-group element given by the inverse of the light-front boost at `k` times
the standard boost at `k`.

Turning the spin state at every momentum by its Melosh rotation takes a canonical-spin state to a
light-front-spin state. This map, `Lorentz.ISL2C.inducedUnitaryRepresentationLightFrontSpinEquiv`,
commutes with every Poincaré transformation and keeps every inner product. So the two descriptions
are unitarily equivalent and give the same transition probabilities. They differ only in how the
spin of a moving particle is labelled.

For spin one-half the spin states are `ℂ²` and the Melosh rotation acts by its own `2 × 2` matrix.
With the light-front momentum `k⁺ = k⁰ + k_z` this matrix is
`!![k⁺ + m c, k_x - k_y I; -k_x - k_y I, k⁺ + m c] / √(2 k⁺ (k⁰ + m c))`. Here `m` is the mass and
`c` the speed of light.

The Melosh rotation at `k` is a rotation about the axis `k⃗ × ẑ`, perpendicular to the momentum and
to the z axis. Its angle is `θ = 2 arctan (√(k_x² + k_y²) / (k⁺ + m c))`. So for every spin the
equivalence turns the spin state at `k` by `exp(-(θ * I) • ∑ i, u i • S_i)`. Here `u` is a unit
vector along `k⃗ × ẑ`, `S_i` the spin matrix along the axis `i` and `I` the imaginary unit.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationLightFrontSpinEquiv` : the unitary equivalence from
  canonical to light-front spin.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv` : at almost every
  momentum it turns the spin state by the Melosh rotation.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_eq_toEuclideanCLM` : for
  spin one-half it multiplies the spin state by the explicit Melosh matrix.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_eq_exp` : for every spin
  it applies the exponential of the spin component along the axis `k⃗ × ẑ`.
- `Lorentz.ISL2C.inducedUnitaryRepresentationLightFrontSpinEquiv_inducedUnitaryRepresentationSpin` :
  it commutes with every Poincaré transformation.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationLightFrontSpinEquiv` : it keeps transition
  amplitudes.

## iii. Table of contents

- A. The equivalence from canonical to light-front spin
- B. Unitarity

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (71),
  the generalized Melosh rotations between two choices of boosts, and the Melosh rotation between
  canonical and light-front spin. <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E71>.
  [ref: polyzou2012_spin]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation built from the standard
  Lorentz transformations. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>.
  [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m) (n : ℕ)

/-!

## A. The equivalence from canonical to light-front spin

-/

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The unitary equivalence from canonical spin to light-front spin, for a particle of positive
mass `m` and spin `n / 2`. Here `c` is the speed of light and `ℏ` is the reduced Planck constant.
At each momentum it turns the spin state by the Melosh rotation, the little-group element by which
the light-front boost and the standard boost differ. -/
def inducedUnitaryRepresentationLightFrontSpinEquiv :
    (inducedUnitaryRepresentationSpin ℏ c hm n).Equiv
      (inducedUnitaryRepresentationLightFrontSpin ℏ c hm n) :=
  inducedUnitaryRepresentationEquiv ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (spinRepresentation c m n) continuous_spinRepresentation_apply
    (norm_spinRepresentation_apply hm.ne') μₘ (massiveLightFrontBoost c hm)
    (measurable_coe_massiveLightFrontBoost hm)

/-- At almost every momentum `k`, the light-front spin state is the canonical spin state turned by
the spin `n / 2` representation of the Melosh rotation. The Melosh rotation is the inverse of the
light-front boost at `k` times the standard boost at `k`. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f =ᵐ[μₘ] fun k =>
      spinRepresentation c m n ⟨(massiveLightFrontBoost c hm k)⁻¹ * standardBoost c hm k,
        (massiveLightFrontBoost c hm).inv_mul_mem_comap_stabilizer (standardBoost c hm) k.2⟩
        (f k) :=
  coeFn_inducedUnitaryRepresentationEquiv _ _ _ _ _ _ _ _ _ f

/-- For spin one-half, `n = 1`, the light-front spin state at almost every momentum `k` is the
canonical spin state multiplied by the explicit Melosh matrix. This matrix is
`!![k⁺ + m c, k_x - k_y I; -k_x - k_y I, k⁺ + m c]` divided by `√(2 k⁺ (k⁰ + m c))`. Here `k⁰` is
`k.1 (Sum.inl 0)`, `k_x`, `k_y`, `k_z` are `k.1 (Sum.inr 0)`, `k.1 (Sum.inr 1)`,
`k.1 (Sum.inr 2)` and `k⁺ = k⁰ + k_z` is the light-front momentum. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_eq_toEuclideanCLM
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm 1 f =ᵐ[μₘ] fun k =>
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (((√(2 * (k.1 (Sum.inl 0) + k.1 (Sum.inr 2)) * (k.1 (Sum.inl 0) + m * c.val)) : ℝ) : ℂ)⁻¹ •
          !![(k.1 (Sum.inl 0) + k.1 (Sum.inr 2) + m * c.val : ℂ),
            k.1 (Sum.inr 0) - k.1 (Sum.inr 1) * Complex.I;
            -k.1 (Sum.inr 0) - k.1 (Sum.inr 1) * Complex.I,
            k.1 (Sum.inl 0) + k.1 (Sum.inr 2) + m * c.val]) (f k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm 1 f] with k hk
  have hkp : k.1 ∈ massShell c m := by
    rw [massShell_eq_orbit_restMomentum hm]
    exact k.2
  rw [hk, spinRepresentation_one]
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_spinOneHalfRepresentation_apply, Matrix.ofLp_toEuclideanCLM,
    coe_massiveLightFrontBoost_inv_mul_standardBoost hm hkp]

/-- At almost every momentum `k`, passing to light-front spin turns the spin state by the
exponential of the spin component along the axis of the Melosh rotation. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_eq_exp
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    ∀ᵐ k ∂μₘ, ∀ u : Fin 3 → ℝ, ∑ i, u i ^ 2 = 1 →
      √(k.1 (Sum.inr 0) ^ 2 + k.1 (Sum.inr 1) ^ 2) • u =
        ![k.1 (Sum.inr 1), -k.1 (Sum.inr 0), 0] →
      inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f k =
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (NormedSpace.exp
          (-((2 * Real.arctan (√(k.1 (Sum.inr 0) ^ 2 + k.1 (Sum.inr 1) ^ 2) /
            (k.1 (Sum.inl 0) + k.1 (Sum.inr 2) + m * c.val)) : ℝ) * Complex.I) •
            ∑ i, (u i : ℂ) • lorentzAlgebra.spinMatrix n i)) (f k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f] with k hk
  intro u hu hpu
  have hkp : k.1 ∈ massShell c m := by
    rw [massShell_eq_orbit_restMomentum hm]
    exact k.2
  rw [hk, ← spinRepresentation_axisAngleRotation hm.ne' u hu]
  exact congrArg (fun A => spinRepresentation c m n A (f k)) (Subtype.ext
    (massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation hm hkp u hu hpu))

/-- The equivalence commutes with every Poincaré transformation `g`. Transforming a
canonical-spin state and then passing to light-front spin gives the same as passing to
light-front spin first and then transforming. -/
lemma inducedUnitaryRepresentationLightFrontSpinEquiv_inducedUnitaryRepresentationSpin
    (g : ISL2C) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n
        (inducedUnitaryRepresentationSpin ℏ c hm n g f) =
      inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g
        (inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n).toIntertwiningMap g f

/-- Going back from light-front spin to canonical spin turns the spin state at each momentum by
the inverse Melosh rotation. It is the equivalence for the two choices of standard Lorentz
transformations swapped. -/
lemma inducedUnitaryRepresentationLightFrontSpinEquiv_symm :
    (inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n).symm =
      inducedUnitaryRepresentationEquiv ℏ (massiveLightFrontBoost c hm)
        (measurable_coe_massiveLightFrontBoost hm) (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ
        (standardBoost c hm) (measurable_coe_standardBoost hm) := rfl

/-!

## B. Unitarity

-/

/-- Passing from canonical to light-front spin keeps the norm of every state of spin `n / 2`. -/
lemma norm_inducedUnitaryRepresentationLightFrontSpinEquiv
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    ‖inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentationEquiv _ _ _ _ _ _ _ _ _ f

/-- Passing from canonical to light-front spin keeps the inner product of any two states of spin
`n / 2`. So both descriptions give the same transition amplitudes. -/
lemma inner_inducedUnitaryRepresentationLightFrontSpinEquiv
    (f f' : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f)
      (inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentationEquiv _ _ _ _ _ _ _ _ _ f f'

end Lorentz.ISL2C
