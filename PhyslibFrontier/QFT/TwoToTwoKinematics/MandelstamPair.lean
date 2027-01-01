/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.HasNonNullResiduals
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Topology
/-!

# Two Mandelstam coordinates on the complex mass shell

## i. Overview

At fixed masses the third invariant is determined by the first two. We use ordered
pairs so that open sets and limits refer to the usual topology in two complex variables.
The orbit statement concerns the full complex Lorentz group, including reflections.

## ii. Key results

- `TwoToTwoKinematics.HasNonNullResiduals.mandelstamPair_eq_iff` identifies the fibers
  of the coordinate map through configurations with non-null residuals.

## iii. Table of contents

- A. The coordinate map
- B. Images of momentum domains

## iv. References

* S. Mandelstam, Determination of the Pion-Nucleon Scattering Amplitude from Dispersion Relations
  and Unitarity. General Theory, Phys. Rev. 112 (1958), pp. 1344–1360, abstract, the scattering
  amplitude as an analytic function of the energy and the momentum transfer.
  <https://journals.aps.org/pr/abstract/10.1103/PhysRev.112.1344>. [ref: mandelstam_1958]
* Mizera, Crossing symmetry in the planar limit, section II.D, the Mandelstam invariants of
  four incoming four-momenta. The reference calls `u` what is `t` here, and conversely.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S2.SS4>. [ref: mizera2021_crossing]
* Wikipedia, Mandelstam variables, introduction, the definitions of `s`, `t` and `u` for two
  incoming and two outgoing particles.
  <https://en.wikipedia.org/wiki/Mandelstam_variables>. [ref: wikipedia_mandelstam_variables]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz ComplexVector Set Filter Topology

noncomputable section

/-!

## A. The coordinate map

-/

/-- The Mandelstam invariants `s` and `t` of a complex two-to-two configuration,
with all four external momenta counted as incoming. The variables are due to
Mandelstam (1958). -/
def mandelstamPair (Z : TwoToTwoKinematics ComplexVector) : ℂ × ℂ :=
  (Z.mandelstam 0 1, Z.mandelstam 0 2)

variable {Z W : TwoToTwoKinematics ComplexVector} {c : SpeedOfLight} {m : Fin 4 → ℝ}
  {D : Set (TwoToTwoKinematics ComplexVector)}

lemma mandelstamPair_eq (Z : TwoToTwoKinematics ComplexVector) :
    Z.mandelstamPair = (Z.mandelstam 0 1, Z.mandelstam 0 2) := rfl

@[simp]
lemma mandelstamPair_complexLorentzGroup_smul (L : complexLorentzGroup)
    (Z : TwoToTwoKinematics ComplexVector) : (L • Z).mandelstamPair = Z.mandelstamPair := by
  simp only [mandelstamPair_eq, mandelstam_complexLorentzGroup_smul]

/-- At fixed masses the Mandelstam pair of a configuration with non-null Gram–Schmidt residuals
of the first three momenta in label order identifies exactly one full complex Lorentz orbit. -/
lemma HasNonNullResiduals.mandelstamPair_eq_iff (h : Z.HasNonNullResiduals)
    (hZ : Z.IsOnShell c m) (hW : W.IsOnShell c m) :
    Z.mandelstamPair = W.mandelstamPair ↔ Z ∈ MulAction.orbit complexLorentzGroup W := by
  rw [h.mem_orbit_iff hZ hW, mandelstamPair_eq, mandelstamPair_eq, Prod.mk.injEq]

@[fun_prop]
lemma continuous_mandelstamPair :
    Continuous (mandelstamPair : TwoToTwoKinematics ComplexVector → ℂ × ℂ) :=
  (continuous_mandelstam 0 1).prodMk (continuous_mandelstam 0 2)

/-!

## B. Images of momentum domains

-/

lemma isConnected_image_mandelstamPair (h : IsConnected D) :
    IsConnected (mandelstamPair '' D) :=
  h.image _ continuous_mandelstamPair.continuousOn

lemma tendsto_mandelstamPair_nhdsWithin_image (Z : TwoToTwoKinematics ComplexVector)
    (D : Set (TwoToTwoKinematics ComplexVector)) :
    Tendsto mandelstamPair (𝓝[D] Z) (𝓝[mandelstamPair '' D] Z.mandelstamPair) :=
  continuous_mandelstamPair.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)

/-- A limit configuration projects to a boundary point in Mandelstam space if its
pair of invariants is not attained in the momentum domain. -/
lemma mandelstamPair_mem_frontier_image (h : Z ∈ closure D)
    (he : Z.mandelstamPair ∉ mandelstamPair '' D) :
    Z.mandelstamPair ∈ frontier (mandelstamPair '' D) :=
  ⟨image_closure_subset_closure_image continuous_mandelstamPair ⟨Z, h, rfl⟩,
    fun hi => he (interior_subset hi)⟩

/-- On a common mass shell a limit configuration with non-null Gram–Schmidt residuals of the
first three momenta in label order gives a Mandelstam boundary point if its full complex
Lorentz orbit misses the domain. -/
lemma HasNonNullResiduals.mandelstamPair_mem_frontier_image (h : Z.HasNonNullResiduals)
    (hD : ∀ W ∈ D, W.IsOnShell c m) (hz : Z ∈ closure D)
    (he : Disjoint (MulAction.orbit complexLorentzGroup Z) D) :
    Z.mandelstamPair ∈ frontier (mandelstamPair '' D) := by
  apply TwoToTwoKinematics.mandelstamPair_mem_frontier_image hz
  rintro ⟨W, hw, heq⟩
  have hZ : Z.IsOnShell c m := closure_minimal (fun W hW => hD W hW) (isClosed_isOnShell c m) hz
  obtain ⟨L, rfl⟩ := (h.mandelstamPair_eq_iff hZ (hD W hw)).mp heq.symm
  exact disjoint_left.mp he ⟨L⁻¹, inv_smul_smul L W⟩ hw

end

end TwoToTwoKinematics
