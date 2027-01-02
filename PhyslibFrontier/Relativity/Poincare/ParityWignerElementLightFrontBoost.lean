/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.LightFrontBoost
public import PhyslibFrontier.Relativity.Poincare.ParityWignerElement
/-!

# The Wigner element of parity for the light-front boosts

## i. Overview

Wigner's one-particle states of a massless particle are built from the states of a reference
momentum, here `masslessMomentum c E 2`, of energy `E > 0` along the z axis. `c` is the speed of
light. The light-front boosts `Lorentz.ISL2C.lightFrontBoost` take the reference momentum to every
four-momentum of the massless mass shell.

Parity reverses the momentum. The lifted rotation by `π` about the y axis brings the reversed
reference momentum back. What is left at each four-momentum `p` is an element of the little group,
the Wigner element of parity (`Lorentz.ISL2C.parityWignerElement`). For the light-front boosts it
is explicit. We write `p_x`, `p_y`, `p_z` for the spatial components `p (Sum.inr 0)`,
`p (Sum.inr 1)`, `p (Sum.inr 2)`. Away from the z axis the Wigner element of parity is lower
triangular. Its helicity phase is `(p_x - p_y I) / √(p_x² + p_y²)`, the phase `exp(-I φ)` of the
azimuthal angle `φ` of the momentum. So parity multiplies a massless state of definite helicity by
a power of this phase.

## ii. Key results

- `Lorentz.ISL2C.coe_parityWignerElement_lightFrontBoost` : the matrix of the Wigner element of
  parity away from the z axis.
- `Lorentz.ISL2C.helicityPhase_parityWignerElement_lightFrontBoost` : its helicity phase is the
  phase `exp(-I φ)` of the azimuthal angle `φ` of the momentum.
- `Lorentz.ISL2C.ae_helicityPhase_parityWignerElement_lightFrontBoost` : the same at almost every
  four-momentum of the massless orbit.

## iii. Table of contents

- A. The Wigner element of parity

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, parity on massless one-particle
  states, with the rotation by `π` about the y axis bringing the reversed momentum back to the z
  axis. [ref: weinberg1995_qft1]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup Matrix Complex
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ} (hE : 0 < E) {p : Vector 3}

/-!

## A. The Wigner element of parity

-/

/-- For the light-front boosts, the Wigner element of parity at a massless four-momentum off the z
axis is lower triangular, with the azimuthal phases of the momentum on its diagonal. -/
lemma coe_parityWignerElement_lightFrontBoost (hp : p ∈ Vector.massShell c 0)
    (h1 : 0 < p (Sum.inl 0) + p (Sum.inr 2)) (h2 : 0 < p (Sum.inl 0) - p (Sum.inr 2)) :
    (parityWignerElement (lightFrontBoost c hE) (rotationAxis 1 Real.pi) p).1 =
      !![((p (Sum.inr 0) : ℂ) + p (Sum.inr 1) * I) /
          ((√(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) : ℝ) : ℂ), 0;
        ((2 * E / (c.val * √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2)) : ℝ) : ℂ),
        ((p (Sum.inr 0) : ℂ) - p (Sum.inr 1) * I) /
          ((√(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) : ℝ) : ℂ)] := by
  have hP : 0 < ((parity : LorentzGroup 3) • p) (Sum.inl 0) +
      ((parity : LorentzGroup 3) • p) (Sum.inr 2) := by
    simp only [parity_smul_apply, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
    linarith
  rw [parityWignerElement_eq, SpecialLinearGroup.coe_mul, coe_parityConjugation,
    coe_lightFrontBoost hE hP, _root_.mul_inv_rev, inv_inv, SpecialLinearGroup.coe_mul,
    conjTranspose_mul, coe_lightFrontBoost hE h1, SpecialLinearGroup.coe_inv,
    coe_rotationAxis_one, adjugate_fin_two_of]
  simp only [parity_smul_apply, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
  have hsh := Vector.apply_inl_zero_sq_eq_sum_sq_of_mem_massShell_zero hp
  rw [Fin.sum_univ_three] at hsh
  have hc := c.pos
  have hρ0 : 0 < p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2 := by nlinarith
  have hcE : 0 ≤ c.val / (2 * E) := by positivity
  have hkey : √(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) *
      √(c.val * (p (Sum.inl 0) - p (Sum.inr 2)) / (2 * E)) =
      c.val * √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) / (2 * E) := by
    rw [show c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E) =
        c.val / (2 * E) * (p (Sum.inl 0) + p (Sum.inr 2)) by ring,
      show c.val * (p (Sum.inl 0) - p (Sum.inr 2)) / (2 * E) =
        c.val / (2 * E) * (p (Sum.inl 0) - p (Sum.inr 2)) by ring,
      Real.sqrt_mul hcE, Real.sqrt_mul hcE,
      mul_mul_mul_comm, Real.mul_self_sqrt hcE, Vector.sqrt_mul_sqrt_of_mem_massShell_zero hp]
    ring
  have hρ := Real.sq_sqrt hρ0.le
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  all_goals
    simp only [← sub_eq_add_neg]
    generalize hs : √(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) = s at *
    generalize hs' : √(c.val * (p (Sum.inl 0) - p (Sum.inr 2)) / (2 * E)) = s' at *
    generalize hr : √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) = ρ at *
    have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (hs ▸ Real.sqrt_pos.2 (by positivity)).ne'
    have hρC : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr ▸ Real.sqrt_pos.2 hρ0).ne'
    have hcC : (c.val : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    have hEC : (E : ℂ) ≠ 0 := ofReal_ne_zero.2 hE.ne'
    have hs'eq : (s' : ℂ) = c.val * ρ / (2 * E) / s := by
      rw [eq_div_iff hsC, mul_comm]
      exact_mod_cast hkey
    have hρ2 : (ρ : ℂ) ^ 2 = p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2 := by exact_mod_cast hρ
    rw [hs'eq]
    try simp only [map_ofNat]
    field_simp
  all_goals first | ring1 | linear_combination (-(c.val : ℂ)) * hρ2 -
    (c.val * (p (Sum.inr 1) : ℂ) ^ 2) * I_sq

/-- For the light-front boosts, the helicity phase of the Wigner element of parity at a massless
four-momentum off the z axis is the phase `exp(-I φ)` of the azimuthal angle `φ` of the momentum.
-/
lemma helicityPhase_parityWignerElement_lightFrontBoost
    (k : MulAction.orbit (restricted 3) (Vector.masslessMomentum c E 2 : Vector 3))
    (h1 : 0 < (k : Vector 3) (Sum.inl 0) + (k : Vector 3) (Sum.inr 2))
    (h2 : 0 < (k : Vector 3) (Sum.inl 0) - (k : Vector 3) (Sum.inr 2)) :
    (Vector.helicityPhase c hE.ne' ⟨parityWignerElement (lightFrontBoost c hE)
      (rotationAxis 1 Real.pi) k, parityWignerElement_mem_comap_stabilizer _
        Vector.toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum k.2⟩ : ℂ) =
      (((k : Vector 3) (Sum.inr 0) : ℂ) - (k : Vector 3) (Sum.inr 1) * I) /
        ((√((k : Vector 3) (Sum.inr 0) ^ 2 + (k : Vector 3) (Sum.inr 1) ^ 2) : ℝ) : ℂ) := by
  have hk : (k : Vector 3) ∈ Vector.massShell c 0 := by
    rw [Vector.massShell_zero_eq_orbit_masslessMomentum hE]
    exact k.2
  rw [Vector.helicityPhase_apply, coe_parityWignerElement_lightFrontBoost hE hk h1 h2]
  rfl

/-- For the light-front boosts, at almost every four-momentum of the massless orbit the helicity
phase of the Wigner element of parity is the phase `exp(-I φ)` of the azimuthal angle `φ` of the
momentum. -/
lemma ae_helicityPhase_parityWignerElement_lightFrontBoost :
    ∀ᵐ k : MulAction.orbit (restricted 3) (Vector.masslessMomentum c E 2 : Vector 3)
      ∂Vector.masslessOrbitMeasure
        (Vector.minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
        (Vector.timeComponent_pos_of_mem_massShell (Vector.masslessMomentum_mem_massShell hE 2)),
      (Vector.helicityPhase c hE.ne' ⟨parityWignerElement (lightFrontBoost c hE)
        (rotationAxis 1 Real.pi) k, parityWignerElement_mem_comap_stabilizer _
          Vector.toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum k.2⟩ : ℂ) =
        (((k : Vector 3) (Sum.inr 0) : ℂ) - (k : Vector 3) (Sum.inr 1) * I) /
          ((√((k : Vector 3) (Sum.inr 0) ^ 2 + (k : Vector 3) (Sum.inr 1) ^ 2) : ℝ) : ℂ) := by
  filter_upwards [Vector.ae_masslessOrbitMeasure_add_pos _ _ 2,
    Vector.ae_masslessOrbitMeasure_sub_pos _ _ 2] with k h1 h2
  exact helicityPhase_parityWignerElement_lightFrontBoost hE k h1 h2

end Lorentz.ISL2C
