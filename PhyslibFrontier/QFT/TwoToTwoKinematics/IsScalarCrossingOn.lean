/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.MandelstamAmplitude
public import PhyslibFrontier.QFT.TwoToTwoKinematics.PhysicalRegionMandelstamRange
public import Mathlib.Analysis.Complex.Convex
/-!

# Pointwise crossing for scalar two-particle amplitudes

## i. Overview

We specify a connected open domain in the two complex Mandelstam variables and
one nonempty set of physical configurations per channel. Particle zero is always
incoming. Its partner labels the process, so even the input amplitudes can be
specified independently. Crossing asks for a single analytic function with those
three boundary values. It does not require symmetry under exchanging arguments.

This version uses ordinary limits from the specified domain, not distributional
boundary values. The physical sets need not include thresholds or singularities.
No prescription for the direction of approach is imposed beyond the choice of
complex domain. In applications this choice must implement the physical prescription.

We give sufficient conditions in momentum space using full complex Lorentz invariance
and local representatives. Constructing the domain and proving the analyticity and
limit hypotheses from quantum field theory remain separate problems.

## ii. Key results

- `TwoToTwoKinematics.IsScalarCrossingOn.eq_of_mandelstamPair_eq` gives independence
  of the choice of physical momenta.
- `TwoToTwoKinematics.IsScalarCrossingOn.eqOn_of_eventuallyEq` compares boundary data
  given a common analytic germ.
- `TwoToTwoKinematics.isScalarCrossingOn_mandelstamAmplitude` transfers momentum-space
  hypotheses to the three physical channels.

## iii. Table of contents

- A. Three physical boundary values
- B. Uniqueness and Lorentz invariance
- C. Entire amplitudes
- D. Sufficient conditions in momentum space

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes
  in general quantum field theory, abstract (motivation).
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz ComplexVector Set Filter Topology

noncomputable section

/-!

## A. Three physical boundary values

-/

/-- A common analytic continuation `F` on the Mandelstam domain `U` for scalar amplitudes
`B j` on physical sets `P j` at masses `m` and speed of light `c`. The incoming pair is
zero and `j`, with `j` equal to one, two or three for the s, t or u channel respectively.
The entries at zero are unused. Boundary values are pointwise limits from inside `U`. -/
structure IsScalarCrossingOn (c : SpeedOfLight) (m : Fin 4 → ℝ)
    (P : Fin 4 → Set (TwoToTwoKinematics (Lorentz.Vector 3)))
    (B : Fin 4 → TwoToTwoKinematics (Lorentz.Vector 3) → ℂ)
    (U : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ) : Prop where
  /-- Each channel contributes physical momenta. -/
  nonempty : ∀ j ≠ 0, (P j).Nonempty
  /-- The external energies have the signs of the indicated channel. -/
  physical : ∀ j ≠ 0, P j ⊆ physicalRegion c m 0 j
  /-- The continuation domain is open. -/
  isOpen : IsOpen U
  /-- The continuation domain connects all three channels. -/
  isConnected : IsConnected U
  /-- The continuation is analytic in both Mandelstam variables. -/
  analytic : AnalyticOnNhd ℂ F U
  /-- Physical pairs lie on the boundary of the continuation domain. -/
  frontier : ∀ j ≠ 0, ∀ K ∈ P j, (K.map ofReal).mandelstamPair ∈ frontier U
  /-- The continuation has the prescribed physical limits. -/
  tendsto : ∀ j ≠ 0, ∀ K ∈ P j,
    Tendsto F (𝓝[U] (K.map ofReal).mandelstamPair) (𝓝 (B j K))

variable {c : SpeedOfLight} {m : Fin 4 → ℝ}
  {P Q : Fin 4 → Set (TwoToTwoKinematics (Lorentz.Vector 3))}
  {B C : Fin 4 → TwoToTwoKinematics (Lorentz.Vector 3) → ℂ}
  {U V : Set (ℂ × ℂ)} {F G : ℂ × ℂ → ℂ} {j k : Fin 4}
  {K W : TwoToTwoKinematics (Lorentz.Vector 3)}

/-- Crossing persists on smaller nonempty physical sets and smaller connected open
continuation domains still approaching those sets. -/
lemma IsScalarCrossingOn.mono (h : IsScalarCrossingOn c m P B U F)
    (hq : ∀ j ≠ 0, Q j ⊆ P j) (hn : ∀ j ≠ 0, (Q j).Nonempty)
    (hv : V ⊆ U) (ho : IsOpen V) (hc : IsConnected V)
    (ha : ∀ j ≠ 0, ∀ K ∈ Q j, (K.map ofReal).mandelstamPair ∈ closure V) :
    IsScalarCrossingOn c m Q B V F where
  nonempty := hn
  physical j hj := (hq j hj).trans (h.physical j hj)
  isOpen := ho
  isConnected := hc
  analytic := h.analytic.mono hv
  frontier j hj K hk := ⟨ha j hj K hk,
    fun hi => (h.frontier j hj K (hq j hj hk)).2 (interior_mono hv hi)⟩
  tendsto j hj K hk := (h.tendsto j hj K (hq j hj hk)).mono_left (nhdsWithin_mono _ hv)

/-!

## B. Uniqueness and Lorentz invariance

-/

lemma IsScalarCrossingOn.nhdsWithin_neBot (h : IsScalarCrossingOn c m P B U F)
    (hj : j ≠ 0) (hk : K ∈ P j) : NeBot (𝓝[U] (K.map ofReal).mandelstamPair) :=
  mem_closure_iff_nhdsWithin_neBot.mp (h.frontier j hj K hk).1

/-- Physical scalar amplitudes obtained by crossing agree at equal Mandelstam pairs. -/
lemma IsScalarCrossingOn.eq_of_mandelstamPair_eq (h : IsScalarCrossingOn c m P B U F)
    (hj : j ≠ 0) (hk : k ≠ 0) (hp : K ∈ P j) (hq : W ∈ P k)
    (he : (K.map ofReal).mandelstamPair = (W.map ofReal).mandelstamPair) :
    B j K = B k W := by
  have := h.nhdsWithin_neBot hj hp
  exact tendsto_nhds_unique (h.tendsto j hj K hp) (he.symm ▸ h.tendsto k hk W hq :
    Tendsto F (𝓝[U] (K.map ofReal).mandelstamPair) (𝓝 (B k W)))

/-- Crossing implies Lorentz invariance between physical configurations in each channel. -/
lemma IsScalarCrossingOn.lorentzGroup_smul (h : IsScalarCrossingOn c m P B U F)
    (hj : j ≠ 0) (hp : K ∈ P j) {Λ : LorentzGroup 3} (hq : Λ • K ∈ P j) :
    B j (Λ • K) = B j K := by
  apply h.eq_of_mandelstamPair_eq hj hj hq hp
  simp only [mandelstamPair_eq, mandelstam_map_ofReal, lorentzGroup_smul_mandelstam]

/-- On a common continuation domain one shared interior analytic germ fixes the scalar
amplitudes on all three physical sets. -/
lemma IsScalarCrossingOn.eqOn_of_eventuallyEq (h : IsScalarCrossingOn c m P B U F)
    (g : IsScalarCrossingOn c m P C U G) {p : ℂ × ℂ} (hp : p ∈ U)
    (he : F =ᶠ[𝓝 p] G) (hj : j ≠ 0) : EqOn (B j) (C j) (P j) := by
  have heq := h.analytic.eqOn_of_preconnected_of_eventuallyEq g.analytic
    h.isConnected.isPreconnected hp he
  intro K hk
  have := h.nhdsWithin_neBot hj hk
  exact tendsto_nhds_unique ((h.tendsto j hj K hk).congr'
    (eventually_mem_nhdsWithin.mono fun _ hx => heq hx)) (g.tendsto j hj K hk)

/-!

## C. Entire amplitudes

For entire functions there is no cut to dictate a side of approach. We take the upper
half-plane in the s variable and leave the t variable unrestricted.

-/

/-- An entire function of the two Mandelstam variables gives pointwise crossing on all
three physical regions for positive masses. -/
lemma isScalarCrossingOn_of_forall_analyticAt (c : SpeedOfLight) (hm : ∀ i, 0 < m i)
    (hf : ∀ p, AnalyticAt ℂ F p) :
    IsScalarCrossingOn c m (physicalRegion c m 0)
      (fun _ K => F (K.map ofReal).mandelstamPair)
      ({s : ℂ | 0 < s.im} ×ˢ univ) F where
  nonempty j hj := by
    have hr := image_mandelstam_physicalRegion_perm (d := 3) c hm (Equiv.swap 1 j)
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj.symm,
      Equiv.swap_apply_left] at hr
    exact image_nonempty.mp (hr.symm ▸ nonempty_Ici)
  physical _ _ := Subset.rfl
  isOpen := (isOpen_lt continuous_const Complex.continuous_im).prod isOpen_univ
  isConnected := ((convex_halfSpace_im_gt 0).isConnected
    ⟨Complex.I, by simp⟩).prod isConnected_univ
  analytic p _ := hf p
  frontier _ _ K _ := by
    simp [frontier, closure_prod_eq, interior_prod_eq, Complex.closure_setOfPred_lt_im,
      (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).interior_eq,
      mandelstamPair_eq, mandelstam_map_ofReal]
  tendsto _ _ _ _ := (hf _).continuousAt.continuousWithinAt

/-!

## D. Sufficient conditions in momentum space

We work on a connected domain at fixed masses with non-null Gram–Schmidt residuals
of the first three momenta in label order. Each physical configuration must be in the
closure of the domain but its Mandelstam pair must lie outside the image. Near each
such pair we require representatives approaching the physical configuration from
inside the domain.

-/

variable {D : Set (TwoToTwoKinematics ComplexVector)}
  {A : TwoToTwoKinematics ComplexVector → ℂ}

variable (hd : ∀ Z ∈ D, Z.IsOnShell c m ∧ Z.HasNonNullResiduals)
  (ha : ∀ (L : complexLorentzGroup) (Z : TwoToTwoKinematics ComplexVector),
    Z ∈ D → L • Z ∈ D → A (L • Z) = A Z)

include hd ha in
/-- For a full complex Lorentz invariant amplitude on a fixed mass shell with non-null
Gram–Schmidt residuals of the first three momenta, crossing of its Mandelstam representative
implies the corresponding physical limits from the momentum domain. -/
lemma IsScalarCrossingOn.tendsto_of_mandelstamAmplitude
    (h : IsScalarCrossingOn c m P B (mandelstamPair '' D) (mandelstamAmplitude D A))
    (hj : j ≠ 0) (hk : K ∈ P j) : Tendsto A (𝓝[D] (K.map ofReal)) (𝓝 (B j K)) :=
  tendsto_of_tendsto_mandelstamAmplitude hd ha (h.tendsto j hj K hk)

include hd ha in
/-- A full complex Lorentz invariant scalar amplitude with analytic local representatives
and the prescribed physical boundary limits gives pointwise crossing in all three channels. -/
lemma isScalarCrossingOn_mandelstamAmplitude (hc : IsConnected D)
    (hn : ∀ j ≠ 0, (P j).Nonempty) (hp : ∀ j ≠ 0, P j ⊆ physicalRegion c m 0 j)
    (hi : ∀ p ∈ mandelstamPair '' D, ∃ L : ℂ × ℂ → TwoToTwoKinematics ComplexVector,
      (∀ᶠ q in 𝓝 p, L q ∈ D ∧ (L q).mandelstamPair = q) ∧ AnalyticAt ℂ (A ∘ L) p)
    (hb : ∀ j ≠ 0, ∀ K ∈ P j, K.map ofReal ∈ closure D ∧
      (K.map ofReal).mandelstamPair ∉ mandelstamPair '' D)
    (hl : ∀ j ≠ 0, ∀ K ∈ P j, ∃ L : ℂ × ℂ → TwoToTwoKinematics ComplexVector,
      Tendsto L (𝓝[mandelstamPair '' D] (K.map ofReal).mandelstamPair) (𝓝[D] (K.map ofReal)) ∧
      ∀ᶠ q in 𝓝[mandelstamPair '' D] (K.map ofReal).mandelstamPair, (L q).mandelstamPair = q)
    (ht : ∀ j ≠ 0, ∀ K ∈ P j, Tendsto A (𝓝[D] (K.map ofReal)) (𝓝 (B j K))) :
    IsScalarCrossingOn c m P B (mandelstamPair '' D) (mandelstamAmplitude D A) where
  nonempty := hn
  physical := hp
  isOpen := isOpen_iff_mem_nhds.mpr fun p h => by
    obtain ⟨L, hL, _⟩ := hi p h
    exact hL.mono fun q hq => ⟨L q, hq⟩
  isConnected := isConnected_image_mandelstamPair hc
  analytic := analyticOnNhd_mandelstamAmplitude hd ha hi
  frontier j hj K hk := (hb j hj K hk).elim mandelstamPair_mem_frontier_image
  tendsto j hj K hk := by
    obtain ⟨L, hL, he⟩ := hl j hj K hk
    exact (tendsto_mandelstamAmplitude_iff hd ha hL he).mpr (ht j hj K hk)

end

end TwoToTwoKinematics
