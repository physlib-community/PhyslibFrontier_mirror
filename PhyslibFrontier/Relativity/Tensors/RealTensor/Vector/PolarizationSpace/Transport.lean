/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.LittleGroupRep
public import PhyslibFrontier.Relativity.SL2C.LittleGroupConj
/-!

# Lorentz transport of vector polarizations

## i. Overview

A change of inertial frame acts on the polarization vector and the four-momentum together.
It preserves the Lorenz condition and takes gauge shifts to gauge shifts. Thus it identifies
physical polarization spaces even for photons, where different four-vectors can represent
the same polarization. For a transformation in the Poincaré cover the identification
intertwines the two little groups related by conjugation.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.transport` : Lorentz transport of real polarizations.
- `Lorentz.Vector.PolarizationSpace.transport_mul_apply` : successive changes of frame.
- `Lorentz.Vector.PolarizationSpace.transport_littleGroupRep_apply` : little-group covariance.

## iii. Table of contents

- A. Transport of polarization classes
- B. Transport of the little-group action

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, gauge freedom of massless fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C

variable {d : ℕ} {k p q : Vector d} {Λ Γ : LorentzGroup d}

/-!

## A. Transport of polarization classes

-/

/-- The Lorentz transformation `Λ` on physical polarizations when it takes the
four-momentum `k` to `p`. Specifying both momenta allows transport between given frames
without choosing representatives of the gauge classes. -/
noncomputable def transport (h : Λ • k = p) : PolarizationSpace k →ₗ[ℝ] PolarizationSpace p :=
  Submodule.mapQ
    ((ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype)
    ((ℝ ∙ p).comap (LinearMap.ker (minkowskiProduct p : Vector d →ₗ[ℝ] ℝ)).subtype)
    ((rep Λ).restrict fun ε hε => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, rep_apply_eq_smul, ← h,
        minkowskiProduct_invariant]
      exact LinearMap.mem_ker.mp hε) fun ε hε => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hε
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_span_singleton]
    refine ⟨a, ?_⟩
    rw [Submodule.subtype_apply] at ha
    simp only [Submodule.subtype_apply, LinearMap.restrict_apply, ← ha, map_smul,
      rep_apply_eq_smul, h]

/-- Transport acts on a polarization class by transforming its representative. -/
lemma transport_mk (h : Λ • k = p) {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0) :
    transport h (mk k ε hε) = mk p (Λ • ε) (by rw [← h, minkowskiProduct_invariant, hε]) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (rep_apply_eq_smul _ ε))

lemma transport_one_apply (x : PolarizationSpace k) :
    transport (one_smul (LorentzGroup d) k) x = x := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [transport_mk]
  exact mk_congr _ _ (one_smul _ _)

/-- Successive changes of frame transport polarizations by the product transformation. -/
lemma transport_mul_apply (h : Λ • k = p) (h' : Γ • p = q) (x : PolarizationSpace k) :
    transport (show (Γ * Λ) • k = q by rw [mul_smul, h, h']) x = transport h' (transport h x) := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [transport_mk, transport_mk, transport_mk]
  exact mk_congr _ _ (mul_smul _ _ _)

/-- The inverse Lorentz transformation restores the original polarization. -/
lemma transport_inv_transport (h : Λ • k = p) (x : PolarizationSpace k) :
    transport (inv_smul_eq_iff.mpr h.symm) (transport h x) = x := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [transport_mk, transport_mk]
  exact mk_congr _ _ (inv_smul_smul _ _)

/-!

## B. Transport of the little-group action

-/

variable (A : SL(2, ℂ)) {v : Vector 3}
  (B : (MulAction.stabilizer (LorentzGroup.restricted 3) v).comap toRestrictedLorentzGroup)

/-- Transport at fixed momentum is the real little-group action. -/
lemma transport_eq_littleGroupRep :
    transport (toLorentzGroup_smul_eq_of_mem_comap_stabilizer B.2) = littleGroupRep v B := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [transport_mk, littleGroupRep_mk]

/-- Transport intertwines the real polarization actions of conjugate little groups. -/
lemma transport_littleGroupRep_apply (x : PolarizationSpace v) :
    transport (rfl : toLorentzGroup A • v = _) (littleGroupRep v B x) =
      littleGroupRep (toLorentzGroup A • v) (littleGroupConj A v B)
        (transport (rfl : toLorentzGroup A • v = _) x) := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [littleGroupRep_mk, transport_mk, transport_mk, littleGroupRep_mk]
  refine mk_congr _ _ ?_
  rw [coe_littleGroupConj_apply, map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul]

end Lorentz.Vector.PolarizationSpace
