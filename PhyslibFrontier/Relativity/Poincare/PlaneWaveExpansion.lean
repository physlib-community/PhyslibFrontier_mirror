/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
/-!

# The plane-wave expansion of a spin-zero wave function

## i. Overview

A one-particle state of spin zero is a wave function `ψ` on an orbit of four-momenta. The induced
representation `Lorentz.ISL2C.inducedRepresentation`, with the trivial representation of the
little group, says how the Poincaré cover acts on it. To see the particle in spacetime one forms
the superposition of plane waves `∑ᶠ k, ψ k * SpaceTime.planeWave ℏ k x`. Here the plane wave
`SpaceTime.planeWave ℏ k x` is `exp(-i ⟪k, x⟫ₘ / ℏ)`, where `ℏ` is the reduced Planck constant.
This is the plane-wave expansion of a field.

In this module we define the plane-wave expansion and prove four facts:

- it is linear in the wave function: the superposition principle;
- it is a scalar field: after transforming the wave function by a Poincaré transformation `g`,
  the field at the event `x` is the old field at the event `g⁻¹ • x`;
- it solves the Klein–Gordon equation with the mass term `⟪q, q⟫ₘ / ℏ²`, where `q` is the
  reference momentum of the orbit. The equation is written with the d'Alembertian
  `SpaceTime.dAlembertian`. On a mass shell, `⟪q, q⟫ₘ` is the square of the product of the
  mass and the speed of light;
- it determines the wave function, since plane waves of different momenta are linearly
  independent.

So on a positive-energy mass shell the expansion turns spin-zero wave functions into
positive-energy Klein–Gordon solutions, on which the Poincaré cover acts as on scalar fields.
Different wave functions give different solutions.

Here the superposition is the finite sum `∑ᶠ`, which is zero by convention when the wave function
is nonzero at infinitely many momenta. For these finite sums the Klein–Gordon equation needs
finite support. So do the linearity under sums and the injectivity. The general superposition is
an integral with a Lorentz-invariant measure on the orbit, `Lorentz.ISL2C.planeWaveIntegral`.

## ii. Key results

- `Lorentz.ISL2C.planeWaveExpansion` : the plane-wave expansion of a spin-zero wave function.
- `Lorentz.ISL2C.planeWaveExpansion_add` : the superposition principle.
- `Lorentz.ISL2C.planeWaveExpansion_inducedRepresentation_trivial` : the expansion transforms as a
  scalar field.
- `Lorentz.ISL2C.dAlembertian_planeWaveExpansion` : the expansion solves the Klein–Gordon
  equation with the mass term of the orbit.
- `Lorentz.ISL2C.planeWaveExpansion_inj` : the expansion determines the wave function.
- `Lorentz.ISL2C.forall_re_planeWaveExpansion_eq_zero_iff` : for positive energies, so does its real
  part.

## iii. Table of contents

- A. The plane-wave expansion
- B. Poincaré covariance
- C. The Klein–Gordon equation
- D. The wave function is determined by its field

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the remark that the Fourier transform of a wave function on a mass
  shell obeys the Klein–Gordon equation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup
open scoped Lorentz.Vector

variable {q : Vector 3}

/-!

## A. The plane-wave expansion

-/

/-- The plane-wave expansion of the spin-zero wave function `ψ` on the momentum orbit of `q`. At
the event `x` it is the superposition `∑ᶠ k, ψ k * SpaceTime.planeWave ℏ k x` of the plane waves
of the momenta on the orbit, with `ℏ` the reduced Planck constant. The sum runs over the momenta
where `ψ` is not zero, and is zero by convention if there are infinitely many. -/
noncomputable def planeWaveExpansion (ℏ : ℝ) (ψ : MulAction.orbit (restricted 3) q → ℂ)
    (x : SpaceTime 3) : ℂ :=
  ∑ᶠ k, ψ k * SpaceTime.planeWave ℏ k x

variable (ℏ : ℝ)

/-- The plane-wave expansion is the superposition of the plane waves weighted by the wave
function. -/
lemma planeWaveExpansion_def (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    planeWaveExpansion ℏ ψ x = ∑ᶠ k, ψ k * SpaceTime.planeWave ℏ k x := rfl

/-- If the wave function vanishes outside a finite set `s` of momenta, the plane-wave expansion
is the sum over `s`. -/
lemma planeWaveExpansion_eq_sum (ψ : MulAction.orbit (restricted 3) q → ℂ)
    {s : Finset (MulAction.orbit (restricted 3) q)} (hs : Function.support ψ ⊆ s)
    (x : SpaceTime 3) :
    planeWaveExpansion ℏ ψ x = ∑ k ∈ s, ψ k * SpaceTime.planeWave ℏ k x :=
  finsum_eq_sum_of_support_subset _ ((Function.support_mul_subset_left _ _).trans hs)

/-- The superposition principle: the plane-wave expansion of the sum of two wave functions is the
sum of their expansions, for wave functions that are nonzero at only finitely many momenta. -/
lemma planeWaveExpansion_add (ψ φ : MulAction.orbit (restricted 3) q → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ (ψ + φ) = planeWaveExpansion ℏ ψ + planeWaveExpansion ℏ φ := by
  funext x
  simp only [planeWaveExpansion_def, Pi.add_apply, add_mul]
  exact finsum_add_distrib (hψ.subset (Function.support_mul_subset_left _ _))
    (hφ.subset (Function.support_mul_subset_left _ _))

/-- Multiplying the wave function by the complex number `a` multiplies its plane-wave expansion
by `a`. -/
lemma planeWaveExpansion_smul (a : ℂ) (ψ : MulAction.orbit (restricted 3) q → ℂ) :
    planeWaveExpansion ℏ (a • ψ) = a • planeWaveExpansion ℏ ψ := by
  funext x
  simp only [planeWaveExpansion_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← smul_eq_mul a, smul_finsum]
  rfl

/-- The plane-wave expansion of the difference of two wave functions is the difference of their
expansions, for wave functions that are nonzero at only finitely many momenta. It follows from the
superposition principle with the second wave function multiplied by `-1`. -/
lemma planeWaveExpansion_sub (ψ φ : MulAction.orbit (restricted 3) q → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ (ψ - φ) = planeWaveExpansion ℏ ψ - planeWaveExpansion ℏ φ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ,
    planeWaveExpansion_add ℏ ψ _ hψ (hφ.subset (Function.support_const_smul_subset _ _)),
    planeWaveExpansion_smul, neg_one_smul, ← sub_eq_add_neg]

/-!

## B. Poincaré covariance

-/

/-- The plane-wave expansion is a scalar field. Transform the spin-zero wave function `ψ` by the
Poincaré transformation `g`, using any standard Lorentz transformations `L`. Its plane-wave
expansion at the event `x` is the old one at the event `g⁻¹ • x`, which `g` moves to `x`. The
translation phase of each momentum is absorbed into its plane wave. -/
lemma planeWaveExpansion_inducedRepresentation_trivial (L : StandardLorentzTransformation q)
    (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    planeWaveExpansion ℏ (inducedRepresentation ℏ L (Representation.trivial ℂ _ ℂ) g ψ) x =
      planeWaveExpansion ℏ ψ (g⁻¹ • x) := by
  let e : Equiv.Perm (MulAction.orbit (restricted 3) q) :=
    MulAction.toPerm (toRestrictedLorentzGroup g.lorentz)
  rw [planeWaveExpansion_def, planeWaveExpansion_def, ← finsum_comp_equiv e]
  congr 1
  funext k
  have hk : toRestrictedLorentzGroup g⁻¹.lorentz • e k = k := by
    rw [lorentz_inv, map_inv, MulAction.toPerm_apply, inv_smul_smul]
  have hk' : toRestrictedLorentzGroup g⁻¹.lorentz • ((e k : MulAction.orbit (restricted 3) q) :
      Vector 3) = k := congrArg Subtype.val hk
  have he : ((e k : MulAction.orbit (restricted 3) q) : Vector 3) = momentumAction.smul g k := by
    rw [MulAction.toPerm_apply, MulAction.orbit.coe_smul, momentumAction_smul]
  rw [inducedRepresentation_trivial_apply, hk, hk', smul_eq_mul,
    mul_comm (translationPhase ℏ g k : ℂ), mul_assoc, he, coe_translationPhase_mul_planeWave]

/-!

## C. The Klein–Gordon equation

-/

/-- The plane-wave expansion solves the Klein–Gordon equation, for a wave function that is
nonzero at only finitely many momenta. The d'Alembertian sends the field to `-⟪q, q⟫ₘ / ℏ²` times
itself. Every momentum on the orbit of `q` has the same square `⟪q, q⟫ₘ`, so each plane wave
solves the same equation. On a mass shell, `⟪q, q⟫ₘ` is the square of the product of the mass and
the speed of light. -/
lemma dAlembertian_planeWaveExpansion (ψ : MulAction.orbit (restricted 3) q → ℂ)
    (hψ : (Function.support ψ).Finite) :
    SpaceTime.dAlembertian (planeWaveExpansion ℏ ψ) =
      (-(⟪q, q⟫ₘ / ℏ ^ 2)) • planeWaveExpansion ℏ ψ := by
  have hs : Function.support ψ ⊆ hψ.toFinset := by rw [Set.Finite.coe_toFinset]
  have hφ : planeWaveExpansion ℏ ψ =
      ∑ k ∈ hψ.toFinset, ψ k • SpaceTime.planeWave ℏ (k : Vector 3) := by
    funext y
    rw [planeWaveExpansion_eq_sum ℏ ψ hs, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hφ]
  exact SpaceTime.dAlembertian_sum_planeWave ℏ _ ψ _
    (fun k _ => Vector.minkowskiProduct_self_eq_of_mem_orbit k.2)

/-!

## D. The wave function is determined by its field

-/

variable {ℏ}

/-- The plane-wave expansion vanishes everywhere only if the wave function is zero. This holds
for a wave function that is nonzero at only finitely many momenta and a nonzero reduced Planck
constant `ℏ`. Plane waves of different momenta are linearly independent, by
`SpaceTime.forall_sum_planeWave_smul_eq_zero_iff`. -/
lemma planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0) (ψ : MulAction.orbit (restricted 3) q → ℂ)
    (hψ : (Function.support ψ).Finite) : planeWaveExpansion ℏ ψ = 0 ↔ ψ = 0 := by
  have hs : Function.support ψ ⊆ hψ.toFinset := by rw [Set.Finite.coe_toFinset]
  refine ⟨fun h => funext fun k => ?_, fun h => ?_⟩
  · by_cases hk : k ∈ hψ.toFinset
    · refine (SpaceTime.forall_sum_planeWave_smul_eq_zero_iff ℏ hℏ hψ.toFinset
        Subtype.val_injective ψ).mp (fun x => ?_) k hk
      simpa [planeWaveExpansion_eq_sum ℏ ψ hs, mul_comm] using congrFun h x
    · simpa using hk
  · funext x
    simp [planeWaveExpansion_def, h]

/-- The real part of the plane-wave expansion vanishes everywhere only if the wave function is zero.
The reference momentum `q` must have positive energy and must not be spacelike. -/
lemma forall_re_planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0) (hq : 0 ≤ ⟪q, q⟫ₘ)
    (ht : 0 < q.timeComponent) {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : (Function.support ψ).Finite) :
    (∀ x, (planeWaveExpansion ℏ ψ x).re = 0) ↔ ψ = 0 := by
  simp only [planeWaveExpansion_eq_sum ℏ ψ hψ.coe_toFinset.ge]
  rw [SpaceTime.forall_re_sum_mul_planeWave_eq_zero_iff ℏ hℏ _ Subtype.val_injective
    fun k k' => Vector.ne_neg_of_mem_orbit hq ht k.2 k'.2, funext_iff]
  exact forall_congr' fun k => by simp

/-- A spin-zero wave function is determined by its plane-wave expansion. Two wave functions with
the same expansion are equal. This holds for wave functions that are nonzero at only finitely many
momenta and a nonzero reduced Planck constant `ℏ`. So the one-particle states of spin zero embed
into the solutions of the Klein–Gordon equation. -/
lemma planeWaveExpansion_inj (hℏ : ℏ ≠ 0) (ψ φ : MulAction.orbit (restricted 3) q → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ ψ = planeWaveExpansion ℏ φ ↔ ψ = φ := by
  rw [← sub_eq_zero, ← planeWaveExpansion_sub ℏ ψ φ hψ hφ]
  exact (planeWaveExpansion_eq_zero_iff hℏ (ψ - φ)
    ((hψ.union hφ).subset (Function.support_sub ψ φ))).trans sub_eq_zero

end Lorentz.ISL2C
