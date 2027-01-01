/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.MandelstamPair
public import Mathlib.Analysis.Analytic.Uniqueness
/-!

# Scalar amplitudes in two Mandelstam variables

## i. Overview

Consider a domain of complex momenta on a common mass shell. Suppose that the first
three momenta have non-null orthogonal residuals in label order. We show that invariance
under the full complex Lorentz group is equivalent to dependence only on the Mandelstam
variables `s` and `t`. Invariance compares points in the domain, even if the domain does
not contain whole orbits. No permutation symmetry of the external particles is required.

To transfer analyticity, we require local choices of momenta for nearby Mandelstam pairs
on which the amplitude is analytic in the pair. At an edge we instead need a choice
approaching a specified configuration from inside the domain. These are conditional
results: neither the existence of such choices nor the field-theoretic analyticity
needed for crossing is assumed to follow from Lorentz invariance.

## ii. Key results

- `TwoToTwoKinematics.exists_eqOn_comp_mandelstamPair_iff` characterizes factorization.
- `TwoToTwoKinematics.analyticOnNhd_mandelstamAmplitude` transfers local analyticity.
- `TwoToTwoKinematics.tendsto_mandelstamAmplitude_iff` compares boundary limits.

## iii. Table of contents

- A. Factorization and uniqueness
- B. Local representatives and analyticity
- C. Boundary values

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  amplitudes of the three processes as one function of `s`, `t` and `u`.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]
* S. Mandelstam, Determination of the Pion-Nucleon Scattering Amplitude from Dispersion Relations
  and Unitarity. General Theory, Phys. Rev. 112 (1958), pp. 1344–1360, abstract, the scattering
  amplitude as an analytic function of the energy and the momentum transfer.
  <https://journals.aps.org/pr/abstract/10.1103/PhysRev.112.1344>. [ref: mandelstam_1958]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz ComplexVector Set Filter Topology

noncomputable section

/-!

## A. Factorization and uniqueness

-/

/-- The scalar amplitude `A` evaluated at a choice of momenta in the domain `D` with
Mandelstam pair `p`. Outside the image of the domain the value is set to zero.
Independence of the choice requires constancy on the fibers of the Mandelstam map. -/
def mandelstamAmplitude (D : Set (TwoToTwoKinematics ComplexVector))
    (A : TwoToTwoKinematics ComplexVector → ℂ) (p : ℂ × ℂ) : ℂ := by
  classical
  exact if h : p ∈ mandelstamPair '' D then A h.choose else 0

variable {Z : TwoToTwoKinematics ComplexVector} {c : SpeedOfLight} {m : Fin 4 → ℝ}
  {D : Set (TwoToTwoKinematics ComplexVector)} {A : TwoToTwoKinematics ComplexVector → ℂ}
  {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {a : ℂ}

lemma mandelstamAmplitude_eq_zero_of_notMem (hp : p ∉ mandelstamPair '' D) :
    mandelstamAmplitude D A p = 0 := by
  simp [mandelstamAmplitude, hp]

lemma mandelstamAmplitude_eqOn (h : EqOn (F ∘ mandelstamPair) A D) :
    EqOn (mandelstamAmplitude D A) F (mandelstamPair '' D) := by
  intro p hp
  obtain ⟨hz, he⟩ := hp.choose_spec
  rw [mandelstamAmplitude, dite_eq_left hp, ← h hz, Function.comp_apply, he]

variable (hD : ∀ Z ∈ D, Z.IsOnShell c m ∧ Z.HasNonNullResiduals)
  (hA : ∀ (L : complexLorentzGroup) (Z : TwoToTwoKinematics ComplexVector),
    Z ∈ D → L • Z ∈ D → A (L • Z) = A Z)

include hD hA in
/-- On a fixed mass shell with non-null Gram–Schmidt residuals of the first three momenta in
label order, the two-variable amplitude recovers any scalar amplitude invariant under the full
complex Lorentz group. -/
lemma mandelstamAmplitude_mandelstamPair (hz : Z ∈ D) :
    mandelstamAmplitude D A Z.mandelstamPair = A Z := by
  have hp : Z.mandelstamPair ∈ mandelstamPair '' D := mem_image_of_mem _ hz
  rw [mandelstamAmplitude, dite_eq_left hp]
  obtain ⟨hw, he⟩ := hp.choose_spec
  obtain ⟨hs, hr⟩ := hD _ hw
  obtain ⟨L, hL⟩ := (hr.mandelstamPair_eq_iff hs (hD Z hz).1).mp he
  rw [← hL] at hw ⊢
  exact hA L Z hz hw

include hD in
/-- On a fixed mass shell with non-null Gram–Schmidt residuals of the first three momenta in
label order, a scalar amplitude depends only on the Mandelstam variables `s` and `t` exactly
when it is invariant under the full complex Lorentz group between configurations in its domain.
-/
lemma exists_eqOn_comp_mandelstamPair_iff :
    (∃ F : ℂ × ℂ → ℂ, EqOn (F ∘ mandelstamPair) A D) ↔
      ∀ (L : complexLorentzGroup) (Z : TwoToTwoKinematics ComplexVector),
        Z ∈ D → L • Z ∈ D → A (L • Z) = A Z := by
  constructor
  · rintro ⟨F, hF⟩ L Z hz hl
    rw [← hF hl, ← hF hz, Function.comp_apply, Function.comp_apply,
      mandelstamPair_complexLorentzGroup_smul]
  · exact fun h => ⟨mandelstamAmplitude D A, fun _ hz =>
      mandelstamAmplitude_mandelstamPair hD h hz⟩

include hD hA

/-!

## B. Local representatives and analyticity

-/

lemma mandelstamAmplitude_eventuallyEq_comp {l : Filter (ℂ × ℂ)}
    {K : ℂ × ℂ → TwoToTwoKinematics ComplexVector}
    (hk : ∀ᶠ q in l, K q ∈ D ∧ (K q).mandelstamPair = q) :
    mandelstamAmplitude D A =ᶠ[l] A ∘ K := by
  filter_upwards [hk] with q hq
  exact (congrArg (mandelstamAmplitude D A) hq.2.symm).trans
    (mandelstamAmplitude_mandelstamPair hD hA hq.1)

/-- A full complex Lorentz invariant amplitude on a common mass shell with non-null
Gram–Schmidt residuals of the first three momenta in label order is analytic in the two
Mandelstam variables wherever it is analytic along some local choice of representative momenta
for nearby pairs. -/
lemma analyticOnNhd_mandelstamAmplitude {U : Set (ℂ × ℂ)}
    (hk : ∀ p ∈ U, ∃ K : ℂ × ℂ → TwoToTwoKinematics ComplexVector,
      (∀ᶠ q in 𝓝 p, K q ∈ D ∧ (K q).mandelstamPair = q) ∧ AnalyticAt ℂ (A ∘ K) p) :
    AnalyticOnNhd ℂ (mandelstamAmplitude D A) U := by
  intro p hp
  obtain ⟨K, hK, ha⟩ := hk p hp
  exact ha.congr (mandelstamAmplitude_eventuallyEq_comp hD hA hK).symm

/-- On a connected Mandelstam region an analytic function matching a full complex Lorentz
invariant amplitude on one local section agrees throughout with its analytic Mandelstam
representative at fixed masses and non-null Gram–Schmidt residuals of the first three momenta
in label order. -/
lemma mandelstamAmplitude_eqOn_of_analyticOnNhd {U : Set (ℂ × ℂ)} (hu : IsPreconnected U)
    (ha : AnalyticOnNhd ℂ (mandelstamAmplitude D A) U) (hf : AnalyticOnNhd ℂ F U)
    (hp : p ∈ U) {K : ℂ × ℂ → TwoToTwoKinematics ComplexVector}
    (hk : ∀ᶠ q in 𝓝 p, K q ∈ D ∧ (K q).mandelstamPair = q)
    (he : A ∘ K =ᶠ[𝓝 p] F) : EqOn (mandelstamAmplitude D A) F U :=
  ha.eqOn_of_preconnected_of_eventuallyEq hf hu hp
    ((mandelstamAmplitude_eventuallyEq_comp hD hA hk).trans he)

/-!

## C. Boundary values

-/

/-- For a full complex Lorentz invariant amplitude at fixed masses and non-null Gram–Schmidt
residuals of the first three momenta in label order, a limit from the Mandelstam image gives the
same limit from the momentum domain at every configuration over the limiting pair. -/
lemma tendsto_of_tendsto_mandelstamAmplitude
    (h : Tendsto (mandelstamAmplitude D A) (𝓝[mandelstamPair '' D] Z.mandelstamPair) (𝓝 a)) :
    Tendsto A (𝓝[D] Z) (𝓝 a) := by
  apply (h.comp (tendsto_mandelstamPair_nhdsWithin_image Z D)).congr'
  exact eventually_mem_nhdsWithin.mono fun _ hz => mandelstamAmplitude_mandelstamPair hD hA hz

/-- For a full complex Lorentz invariant amplitude at fixed masses and non-null Gram–Schmidt
residuals of the first three momenta in label order, the limits from the Mandelstam image and
the momentum domain are equivalent when nearby pairs admit representatives approaching the
target configuration. -/
lemma tendsto_mandelstamAmplitude_iff {K : ℂ × ℂ → TwoToTwoKinematics ComplexVector}
    (hk : Tendsto K (𝓝[mandelstamPair '' D] Z.mandelstamPair) (𝓝[D] Z))
    (he : ∀ᶠ q in 𝓝[mandelstamPair '' D] Z.mandelstamPair, (K q).mandelstamPair = q) :
    Tendsto (mandelstamAmplitude D A) (𝓝[mandelstamPair '' D] Z.mandelstamPair) (𝓝 a) ↔
      Tendsto A (𝓝[D] Z) (𝓝 a) := by
  refine ⟨tendsto_of_tendsto_mandelstamAmplitude hD hA, fun h => ?_⟩
  exact (h.comp hk).congr' (mandelstamAmplitude_eventuallyEq_comp hD hA
    ((hk.eventually eventually_mem_nhdsWithin).and he)).symm

end

end TwoToTwoKinematics
