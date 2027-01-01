/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.LittleGroupRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexLittleGroupRep
public import PhyslibFrontier.Relativity.SL2C.LittleGroupConj
/-!

# Lorentz transport of vector polarizations

## i. Overview

A change of inertial frame acts on the polarization vector and the four-momentum together.
It preserves the Lorenz condition and takes gauge shifts to gauge shifts. Thus it identifies
physical polarization spaces even for photons, where different four-vectors can represent
the same polarization. For a transformation in the Poincaré cover the identification
intertwines the two little groups related by conjugation.

Two matrices of `SL(2, ℂ)` can take the same four-momentum `v` to the same four-momentum `u`.
Then one is the other times an element of the little group of `v`. Transport along the two
differs by the action of that little-group element on the polarizations. For a photon this
changes only the phases of its two circular polarizations.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.transport` : Lorentz transport of real polarizations.
- `Lorentz.Vector.PolarizationSpace.transport_mul_apply` : successive changes of frame.
- `Lorentz.Vector.PolarizationSpace.transport_transport_inv` : transporting back and forth restores
  the polarization.
- `Lorentz.Vector.PolarizationSpace.baseChange_transport_apply_congr` : a polarization field
  transported from equal points along equal Lorentz transformations gives the same polarization.
- `Lorentz.Vector.PolarizationSpace.transport_littleGroupRep_apply` : little-group covariance.
- `Lorentz.Vector.PolarizationSpace.transport_eq_comp_transport` : transport along a product of
  Lorentz transformations.
- `Lorentz.Vector.PolarizationSpace.transport_apply_of_eq_one` : the identity transformation
  leaves polarizations unchanged.
- `Lorentz.Vector.PolarizationSpace.baseChange_transport_apply_of_eq_one` : the same holds for the
  complex polarizations.
- `Lorentz.Vector.PolarizationSpace.transport_eq_comp_littleGroupRep` : two `SL(2, ℂ)` matrices
  that take a four-momentum to the same momentum transport its polarizations in ways differing by
  the little-group action.
- `Lorentz.Vector.PolarizationSpace.baseChange_transport_eq_comp_complexLittleGroupRep` : the same
  holds for the complex polarizations.

## iii. Table of contents

- A. Transport of polarization classes
- B. Transport of the little-group action
- C. Two matrices with the same final momentum

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, gauge freedom of massless fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C TensorProduct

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

/-- Transporting back by the inverse Lorentz transformation and then forward by the
transformation itself restores the original polarization. -/
lemma transport_transport_inv (h : Λ • k = p) (x : PolarizationSpace p) :
    transport h (transport (inv_smul_eq_iff.mpr h.symm) x) = x := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [transport_mk, transport_mk]
  exact mk_congr _ _ (smul_inv_smul _ _)

/-- Transport of polarizations along a product of two Lorentz transformations is transport along
the one applied first, followed by transport along the other. -/
lemma transport_eq_comp_transport {Θ : LorentzGroup d} (e : Θ = Γ * Λ)
    (h₀ : Λ • k = p) (h₁ : Γ • p = q) (h : Θ • k = q) :
    transport h = (transport h₁).comp (transport h₀) := by
  subst e
  exact LinearMap.ext (transport_mul_apply h₀ h₁)

/-- The identity Lorentz transformation leaves every polarization unchanged, however it is
written. -/
lemma transport_apply_of_eq_one (e : Λ = 1) (h : Λ • k = k) (x : PolarizationSpace k) :
    transport h x = x := by
  subst e
  exact transport_one_apply x

/-- A polarization field, transported from two equal points along two equal Lorentz
transformations, gives the same complex polarization. -/
lemma baseChange_transport_apply_congr {ι : Type*} {f : ι → Vector d}
    (ψ : (i : ι) → ℂ ⊗[ℝ] PolarizationSpace (f i)) {i j : ι} (hij : i = j) (e : Λ = Γ)
    (h : Λ • f i = p) (h' : Γ • f j = p) :
    (transport h).baseChange ℂ (ψ i) = (transport h').baseChange ℂ (ψ j) := by
  subst hij e
  rfl

/-- Transport of complex polarizations along a Lorentz transformation equal to the identity leaves
them unchanged. -/
lemma baseChange_transport_apply_of_eq_one (e : Λ = 1) (h : Λ • k = k)
    (x : ℂ ⊗[ℝ] PolarizationSpace k) : (transport h).baseChange ℂ x = x := by
  rw [show transport h = LinearMap.id from LinearMap.ext (transport_apply_of_eq_one e h),
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- Transporting complex polarizations back by the inverse Lorentz transformation and then
forward restores them. -/
lemma baseChange_transport_baseChange_transport_inv (h : Λ • k = p)
    (x : ℂ ⊗[ℝ] PolarizationSpace p) :
    (transport h).baseChange ℂ ((transport (inv_smul_eq_iff.mpr h.symm)).baseChange ℂ x) = x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show (transport h).comp (transport (inv_smul_eq_iff.mpr h.symm)) = LinearMap.id from
      LinearMap.ext (transport_transport_inv h), LinearMap.baseChange_id, LinearMap.id_apply]

/-- Transporting complex polarizations by a Lorentz transformation and then back by its inverse
restores them. -/
lemma baseChange_transport_inv_baseChange_transport (h : Λ • k = p)
    (x : ℂ ⊗[ℝ] PolarizationSpace k) :
    (transport (inv_smul_eq_iff.mpr h.symm)).baseChange ℂ ((transport h).baseChange ℂ x) = x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show (transport (inv_smul_eq_iff.mpr h.symm)).comp (transport h) = LinearMap.id from
      LinearMap.ext (transport_inv_transport h), LinearMap.baseChange_id, LinearMap.id_apply]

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

/-!

## C. Two matrices with the same final momentum

-/

variable {u : Vector 3}

/-- Two `SL(2, ℂ)` matrices `A₁` and `A₂ = A₁ * B` that take a four-momentum to the same momentum
transport its polarizations in ways differing by the action of the little-group element `B`. -/
lemma transport_eq_comp_littleGroupRep {A₁ A₂ : SL(2, ℂ)} (hB : A₂ = A₁ * B)
    (h : toLorentzGroup A₁ • v = u) (h' : toLorentzGroup A₂ • v = u) :
    transport h' = (transport h).comp (littleGroupRep v B) := by
  subst hB
  refine LinearMap.ext fun x => ?_
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [LinearMap.comp_apply, littleGroupRep_mk, transport_mk, transport_mk]
  exact mk_congr _ _ (by rw [map_mul, mul_smul])

/-- Two `SL(2, ℂ)` matrices `A₁` and `A₂ = A₁ * B` that take a four-momentum to the same momentum
transport its complex polarizations in ways differing by the action of the little-group element
`B`. -/
lemma baseChange_transport_eq_comp_complexLittleGroupRep {A₁ A₂ : SL(2, ℂ)} (hB : A₂ = A₁ * B)
    (h : toLorentzGroup A₁ • v = u) (h' : toLorentzGroup A₂ • v = u) :
    (transport h').baseChange ℂ = (transport h).baseChange ℂ ∘ₗ complexLittleGroupRep v B := by
  rw [complexLittleGroupRep_apply, ← LinearMap.baseChange_comp,
    transport_eq_comp_littleGroupRep B hB h h']

end Lorentz.Vector.PolarizationSpace
