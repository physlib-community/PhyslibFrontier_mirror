/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.JacobiMatrixOn
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.TimelikeSplitting
/-!

# Compactness of the future horismos from null focusing

## i. Overview

For rays normal to a trapped surface, the initial expansion gives a focusing time
bound for each ray. A generator of the future horismos can end at a focal point
but cannot pass through one. Thus only the part of each ray up to its bound is
needed to cover the horismos. Compactness of the space of initial directions and
continuity of the initial expansion make this a compact parameter region.

We separate the geometric inputs from the compactness argument. `JacobiCover`
requires a representation of each event off the source by a segment without interior
focusing. The screen equations and null convergence are needed only on these
segments. Screen frames need not vary continuously between rays. The evaluation
map is a total function whose values outside its physical domain are irrelevant.

The conclusion concerns missing parameters in that domain. To interpret it as
null incompleteness one still needs the maximal geodesic flow, compact normalized
normal data, and the geometric theorem giving the required segments.

The source need not be achronal for the obstruction to extension. Restricting it
to its own future horismos leaves exactly the same events to cover. The label
space is unchanged and may still include unused directions.

## ii. Key results

- `JacobiCover.le_focusingBound` : length bound in affine parameter.
- `JacobiCover.isFutureTrappedSet` : compactness from existence through the bound.
- `JacobiCover.exists_le_focusingBound_and_notMem` : obstruction from a noncompact observer space.

## iii. Table of contents

- A. Covering segments
- B. Focusing bounds
- C. Compactness and trapping
- D. Obstruction to extension

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Proposition 3.6](https://arxiv.org/pdf/2206.05939#page=14) and
  [Theorem 3.9](https://arxiv.org/pdf/2206.05939#page=17). [ref: steinbauer2022singularity]

-/

@[expose] public section

open Set Matrix
open scoped Manifold ContDiff

namespace GeneralRelativity.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {L : Type*} [TopologicalSpace L]

/-!

## A. Covering segments

-/

/-- Data for covering the future horismos of a source `P` by initially converging
beams with screen dimension `d`. Labels in `L` represent initial ray directions.
`D` specifies the allowed pairs of label and affine parameter for evaluation by `γ`.
The initial expansion `θ` is the trace, not the mean, of the initial optical matrix. -/
structure JacobiCover (P : Set M) (d : ℕ) (D : Set (L × ℝ)) (γ : L × ℝ → M)
    (θ : L → ℝ) : Prop where
  /-- Every ray is defined at its starting point. -/
  initial : ∀ l, (l, 0) ∈ D
  /-- Events depend continuously on initial direction and affine parameter. -/
  continuousOn : ContinuousOn γ D
  /-- The initial expansion varies continuously with direction. -/
  continuous_expansion : Continuous θ
  /-- The initial expansion is negative in every labelled ray direction. -/
  expansion_neg : ∀ l, θ l < 0
  /-- Each event off the source on the horismos admits a segment satisfying the screen
  Jacobi equation and null convergence with no focal point before the endpoint. -/
  cover : ∀ p ∈ T.futureHorismos P \ P, ∃ l t, 0 < t ∧ γ (l, t) = p ∧
    (∀ s ∈ Icc 0 t, (l, s) ∈ D) ∧
    ∃ A V R : ℝ → Matrix (Fin d) (Fin d) ℝ, JacobiMatrixOn A V R (Icc 0 t) ∧
      A 0 = 1 ∧ (V 0).IsSymm ∧ (V 0).trace = θ l ∧
      (∀ s ∈ Ioo 0 t, 0 ≤ (R s).trace) ∧ (∀ s ∈ Ioo 0 t, (A s).det ≠ 0)

namespace JacobiCover

variable {T} {P : Set M} {d : ℕ} {D : Set (L × ℝ)} {γ : L × ℝ → M} {θ : L → ℝ}
  (h : T.JacobiCover P d D γ θ)

/-!

## B. Focusing bounds

-/

/-- For a ray direction `l` with negative initial expansion `θ l`, the affine time from
the source to focusing of the shear-free vacuum comparison beam of screen dimension `d`.
At zero initial expansion the formula returns zero, but the beam does not focus. -/
noncomputable def focusingBound (d : ℕ) (θ : L → ℝ) (l : L) : ℝ := 0 - d / θ l

include h

lemma continuous_focusingBound : Continuous (focusingBound d θ) :=
  continuous_const.sub (continuous_const.div h.continuous_expansion
    (fun l => (h.expansion_neg l).ne))

/-- Under null convergence an initially converging twist-free beam with orthonormal
initial separations cannot remain
regular in the interior of a segment longer than its focusing bound. -/
lemma le_focusingBound {l : L} {t : ℝ} {A V R : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hj : JacobiMatrixOn A V R (Icc 0 t)) (ha : A 0 = 1) (hv : (V 0).IsSymm)
    (he : (V 0).trace = θ l) (hr : ∀ s ∈ Ioo 0 t, 0 ≤ (R s).trace)
    (hreg : ∀ s ∈ Ioo 0 t, (A s).det ≠ 0) : t ≤ focusingBound d θ l := by
  by_contra! ht
  rw [focusingBound, ← he] at ht
  obtain ⟨s, hs, v, hne, hz⟩ := hj.exists_mulVec_eq_zero_of_eq_one ha hv hr
    (he.trans_lt (h.expansion_neg l)) ht.le
  exact hreg s ⟨hs.1, hs.2.trans_lt ht⟩ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hz⟩)

/-- In a Jacobi cover, every event on the future horismos outside the source is reached
by a covering ray no later than its focusing bound. -/
lemma exists_le_focusingBound {p : M} (hp : p ∈ T.futureHorismos P \ P) :
    ∃ l t, t ∈ Ioc 0 (focusingBound d θ l) ∧ (l, t) ∈ D ∧ γ (l, t) = p := by
  obtain ⟨l, t, ht, rfl, hd, A, V, R, hj, ha, hv, he, hr, hreg⟩ := h.cover p hp
  exact ⟨l, t, ⟨ht, h.le_focusingBound hj ha hv he hr hreg⟩, hd t ⟨ht.le, le_rfl⟩, rfl⟩

omit h in
/-- Under global hyperbolicity and causal-timelike push-up a compact source and its
part on the future horismos admit exactly the same Jacobi covers. -/
lemma inter_futureHorismos_iff [T2Space M] [I.Boundaryless] (hg : T.IsGloballyHyperbolic)
    (hu : T.HasCausalTimelikePushUp) (hp : IsCompact P) :
    T.JacobiCover (P ∩ T.futureHorismos P) d D γ θ ↔ T.JacobiCover P d D γ θ := by
  constructor
  · intro hc
    refine { hc with cover := ?_ }
    rw [← hg.futureHorismos_sdiff_inter_futureHorismos hu hp]
    exact hc.cover
  intro hc
  refine { hc with cover := ?_ }
  rw [hg.futureHorismos_sdiff_inter_futureHorismos hu hp]
  exact hc.cover

variable [CompactSpace L]

/-- In a Jacobi cover, a compact family of initial directions has a uniform upper
bound on the focusing times of the shear-free vacuum comparison beams. -/
lemma exists_uniform_focusingBound : ∃ b : ℝ, ∀ l, focusingBound d θ l ≤ b := by
  obtain ⟨b, hb⟩ := (isCompact_range h.continuous_focusingBound).bddAbove
  exact ⟨b, fun l => hb (mem_range_self l)⟩

/-!

## C. Compactness and trapping

-/

/-- In a Jacobi cover with a compact family of initial directions, the pairs of direction
and affine parameter up to the individual focusing
bounds form a compact set. -/
lemma isCompact_Icc_focusingBound :
    IsCompact {x : L × ℝ | x.2 ∈ Icc 0 (focusingBound d θ x.1)} := by
  obtain ⟨b, hb⟩ := h.exists_uniform_focusingBound
  refine (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := b))).of_isClosed_subset
    ?_ (fun x hx => ⟨mem_univ _, hx.1, hx.2.trans (hb x.1)⟩)
  exact (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (h.continuous_focusingBound.comp continuous_fst))

/-- If the rays of a Jacobi cover with a compact space of initial directions exist
through their individual focusing bounds, the future horismos of a compact source
lies in a compact region even without global hyperbolicity. -/
lemma exists_isCompact_superset (hp : IsCompact P)
    (hd : ∀ l, ∀ t ∈ Ioc 0 (focusingBound d θ l), (l, t) ∈ D) :
    ∃ K, IsCompact K ∧ T.futureHorismos P ⊆ K := by
  have hs : {x : L × ℝ | x.2 ∈ Icc 0 (focusingBound d θ x.1)} ⊆ D := by
    rintro ⟨l, t⟩ ⟨ht, hb⟩
    rcases ht.eq_or_lt with he | he
    · have e : 0 = t := he
      exact e ▸ h.initial l
    exact hd l t ⟨he, hb⟩
  refine ⟨_, hp.union (h.isCompact_Icc_focusingBound.image_of_continuousOn
    (h.continuousOn.mono hs)), ?_⟩
  intro p hmem
  by_cases hP : p ∈ P
  · exact Or.inl hP
  obtain ⟨l, t, ht, _, he⟩ := h.exists_le_focusingBound ⟨hmem, hP⟩
  exact Or.inr ⟨(l, t), ⟨ht.1.le, ht.2⟩, he⟩

variable [T2Space M] [I.Boundaryless]

/-- In a globally hyperbolic spacetime a compact achronal source is future trapped
if the rays of a Jacobi cover with a compact space of initial directions exist through
the focusing times of their shear-free vacuum comparison beams. -/
lemma isFutureTrappedSet (hg : T.IsGloballyHyperbolic) (hp : IsCompact P)
    (ha : T.IsAchronal P) (hd : ∀ l, ∀ t ∈ Ioc 0 (focusingBound d θ l), (l, t) ∈ D) :
    T.IsFutureTrappedSet P := by
  obtain ⟨_, hk, hs⟩ := h.exists_isCompact_superset hp hd
  exact hg.isFutureTrappedSet_of_futureHorismos_subset hp ha hk hs

/-- Under global hyperbolicity and causal-timelike push-up the part of a compact
source on its future horismos is future trapped if all rays of a Jacobi cover with
compact direction space exist through the focusing times of their shear-free vacuum
comparison beams. -/
lemma isFutureTrappedSet_inter_futureHorismos (hg : T.IsGloballyHyperbolic)
    (hu : T.HasCausalTimelikePushUp) (hp : IsCompact P)
    (hd : ∀ l, ∀ t ∈ Ioc 0 (focusingBound d θ l), (l, t) ∈ D) :
    T.IsFutureTrappedSet (P ∩ T.futureHorismos P) :=
  ((inter_futureHorismos_iff hg hu hp).mpr h).isFutureTrappedSet hg
    (hp.inter_right (hg.isClosed_futureHorismos hp)) (T.isAchronal_inter_futureHorismos P) hd

/-!

## D. Obstruction to extension

-/

variable {S : Type*} [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]
  [NoncompactSpace S] (F : T.TimelikeSplitting S)

include F

/-- With global hyperbolicity, causal-timelike push-up and a timelike splitting
over a connected noncompact observer space, a Jacobi cover with a compact space of
initial directions from a nonempty compact achronal source lacks some ray parameter
by the focusing time of the corresponding shear-free vacuum comparison beam. -/
lemma exists_le_focusingBound_and_notMem (hg : T.IsGloballyHyperbolic)
    (hu : T.HasCausalTimelikePushUp)
    (hp : IsCompact P) (ha : T.IsAchronal P) (hne : P.Nonempty) :
    ∃ l t, t ∈ Ioc 0 (focusingBound d θ l) ∧ (l, t) ∉ D := by
  by_contra! hd
  exact F.not_isFutureTrappedSet hg hu hne (h.isFutureTrappedSet hg hp ha hd)

/-- Under global hyperbolicity and causal-timelike push-up with a timelike splitting
over a connected noncompact observer space, a Jacobi cover of a nonempty compact source
with compact direction space must lack an affine parameter value on at least one ray
by the focusing time of its shear-free vacuum comparison beam. -/
lemma exists_le_focusingBound_and_notMem_of_isCompact (hg : T.IsGloballyHyperbolic)
    (hu : T.HasCausalTimelikePushUp) (hp : IsCompact P) (hne : P.Nonempty) :
    ∃ l t, t ∈ Ioc 0 (focusingBound d θ l) ∧ (l, t) ∉ D := by
  by_contra! hd
  obtain ⟨K, hk, hs⟩ := h.exists_isCompact_superset hp hd
  obtain ⟨p, hmem, hn⟩ := F.exists_mem_futureHorismos_sdiff_notMem hg hu hp hne hk
  exact hn (hs hmem.1)

end JacobiCover

end GeneralRelativity.LorentzianMetric.TimeOrientation
