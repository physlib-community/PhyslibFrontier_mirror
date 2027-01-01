/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.KMSState

/-!
# Modular conjugation in thermal equilibrium

## i. Overview

Modular conjugation is an antiunitary involution on the GNS space of an equilibrium
state. It sends the GNS vector of an analytic operator’s adjoint to the vector of
the operator evolved halfway across the KMS strip. It converts left multiplication
into a right action. At zero inverse temperature the imaginary shift vanishes.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState.modularConjugation` is the antiunitary involution.
* `CStarDynamicalSystem.IsKMSState.eq_zero_of_mem_gnsWeakClosure_apply_one` shows
  that the equilibrium vector separates the weak closure of the represented algebra.

## iii. Table of contents

- A. Imaginary time evolution
- B. The graph of modular conjugation
- C. Modular conjugation
- D. The commutant and separation

## iv. References

* R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical
  mechanics, Commun. Math. Phys. 5 (1967), pp. 215–236, abstract (a conjugation on the
  representation space of an equilibrium state which maps the observable algebra onto its
  commutant). <https://projecteuclid.org/euclid.cmp/1103840050>.
  [ref: haag_hugenholtz_winnink_1967]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.5.2, Theorem 2.5.14](https://doi.org/10.1007/978-3-662-02520-8_2) (the Tomita–Takesaki
  theorem, on modular conjugation). [ref: bratteli_robinson_1]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3](https://doi.org/10.1007/978-3-662-03444-6_3) (the state vector of an equilibrium state separates the weak
  closure of the represented algebra). [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CStarDynamicalSystem.IsKMSState

open ProbabilisticTheory Constants Complex Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {τ : CStarDynamicalSystem 𝒜} {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State}
  (h : τ.IsKMSState β ω)

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom
local notation "δ" => (I * ℏ * β / 2 : ℂ)

variable (τ β ω)

/-- Pairs of analytic GNS vectors related by the adjoint and imaginary half shift. -/
private def analyticPairs :
    Set (ω.extend.GNS × ω.extend.GNS) :=
  {p | ∃ (A : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f ∧ (∀ t : ℝ, f t = τ t A) ∧
    (π₀ (star A) Ω, π₀ (f δ) Ω) = p}

variable {τ β ω}

/-- Modular conjugation on the GNS space of an equilibrium state, the conjugation of Haag,
Hugenholtz and Winnink [ref: haag_hugenholtz_winnink_1967]. -/
@[no_expose] noncomputable def modularConjugation (_h : τ.IsKMSState β ω) :
    ω.extend.GNS → ω.extend.GNS :=
  fun x => Classical.epsilon fun y => (x, y) ∈ closure (analyticPairs τ β ω)

/-! ## A. Imaginary time evolution -/

include h in
/-- Evolution halfway across the KMS strip preserves the expectation of an
entire analytic operator in equilibrium. -/
lemma extend_half_shift {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) : ω.extend (f δ) = ω.extend A := by
  by_cases hb : β = 0
  · simpa [hb] using congrArg ω.extend (ha 0)
  have hd : Differentiable ℂ (fun z => ω.extend (f z)) := by
    simpa using ω.differentiable_extend_mul 1 hf
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ofReal_ne_zero.mpr ht)⟩
  have he : (fun z => ω.extend (f z)) = fun _ => ω.extend A := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hd.analyticAt z)
      (fun _ _ => analyticAt_const) (ht.frequently (Frequently.of_forall fun t => ?_))
    rw [ha, h.extend_evolution hb]
  exact congrFun he δ

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
private lemma exists_star_half_shift {A : 𝒜} {f : ℂ → 𝒜}
    (hf : Differentiable ℂ f) (ha : ∀ t : ℝ, f t = τ t A) :
    ∃ g : ℂ → 𝒜, Differentiable ℂ g ∧ (∀ t : ℝ, g t = τ t (star (f δ))) ∧ g δ = star A := by
  have hd := hf.comp (differentiable_id.const_add δ)
  refine ⟨fun z => star (f (δ + (starRingEnd ℂ) z)),
    fun z => differentiableAt_star_conj_iff.mpr (hd _), fun t => ?_, ?_⟩
  · simp only [conj_ofReal, apply_add_ofReal_of_differentiable hf ha, map_star]
  · have h0 : f 0 = A := by simpa using ha 0
    simp [map_ofNat, map_div₀, neg_div, h0]

include h in
/-- The GNS inner product of two analytic operators evolved halfway across the KMS
strip equals that of their original adjoints in reverse order. -/
lemma inner_half_shift {A B : 𝒜} {f g : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) (hg : Differentiable ℂ g) (hb : ∀ t : ℝ, g t = τ t B) :
    ⟪π₀ (f δ) Ω, π₀ (g δ) Ω⟫_ℂ = ⟪π₀ (star B) Ω, π₀ (star A) Ω⟫_ℂ := by
  obtain ⟨k, hk, hkt, hkδ⟩ := exists_star_half_shift (β := β) hf ha
  have he := h.extend_half_shift (A := star (f δ) * g δ)
    (hk.mul (hg.comp (differentiable_id.const_add δ))) (fun t => by
      simp only [id_eq, Pi.mul_apply, Function.comp_apply, hkt, map_mul,
        apply_add_ofReal_of_differentiable hg hb])
  simp only [id_eq, Pi.mul_apply, Function.comp_apply, hkδ, add_halves,
    h.extend_mul_apply _ hg hb] at he
  simp only [State.gnsStarAlgHom_apply_toPreGNS, mul_one]
  simpa [PositiveLinearMap.preGNS_inner_def] using he.symm

/-! ## B. The graph of modular conjugation -/

private lemma swap_mem_analyticPairs {p : ω.extend.GNS × ω.extend.GNS}
    (hp : p ∈ analyticPairs τ β ω) : p.swap ∈ analyticPairs τ β ω := by
  obtain ⟨A, f, hf, ha, rfl⟩ := hp
  obtain ⟨g, hg, hgt, hgδ⟩ := exists_star_half_shift (β := β) hf ha
  exact ⟨star (f δ), g, hg, hgt, by simp [hgδ]⟩

private lemma denseRange_fst : DenseRange (fun p : analyticPairs τ β ω => p.val.1) := by
  have hd := ω.denseRange_gnsStarAlgHom_apply_one.comp
    τ.dense_isEntireAnalytic.denseRange_subtypeVal
    ((map_continuous π₀).clm_apply continuous_const)
  intro x
  refine closure_mono ?_ (hd x)
  rintro _ ⟨⟨A, ha⟩, rfl⟩
  obtain ⟨f, hf, hb⟩ := IsEntireAnalytic.star ha
  exact ⟨⟨_, star A, f, hf, hb, rfl⟩, by simp⟩

include h

private lemma inner_of_mem_closure {p q : ω.extend.GNS × ω.extend.GNS}
    (hp : p ∈ closure (analyticPairs τ β ω)) (hq : q ∈ closure (analyticPairs τ β ω)) :
    ⟪p.2, q.2⟫_ℂ = ⟪q.1, p.1⟫_ℂ := by
  refine closure_minimal (t := {p | ⟪p.2, q.2⟫_ℂ = ⟪q.1, p.1⟫_ℂ}) ?_
    (by apply isClosed_eq <;> fun_prop) hp
  intro p hp
  refine closure_minimal (t := {q | ⟪p.2, q.2⟫_ℂ = ⟪q.1, p.1⟫_ℂ}) ?_
    (by apply isClosed_eq <;> fun_prop) hq
  intro q hq
  obtain ⟨A, f, hf, ha, rfl⟩ := hp
  obtain ⟨B, g, hg, hb, rfl⟩ := hq
  exact h.inner_half_shift hf ha hg hb

private lemma dist_of_mem_closure {p q : ω.extend.GNS × ω.extend.GNS}
    (hp : p ∈ closure (analyticPairs τ β ω)) (hq : q ∈ closure (analyticPairs τ β ω)) :
    dist p.2 q.2 = dist p.1 q.1 := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, h.inner_of_mem_closure hp hp,
    h.inner_of_mem_closure hp hq, h.inner_of_mem_closure hq hp, h.inner_of_mem_closure hq hq]
  congr 1
  abel

private lemma exists_mem_closure (x : ω.extend.GNS) :
    ∃ y, (x, y) ∈ closure (analyticPairs τ β ω) := by
  obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_fst (τ := τ) (β := β) (ω := ω) x)
  choose p hp using hu
  dsimp only at hp
  have hc : CauchySeq (fun n => (p n).val.2) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    refine ⟨N, fun m hm n hn' => ?_⟩
    rw [h.dist_of_mem_closure (subset_closure (p m).property) (subset_closure (p n).property),
      hp, hp]
    exact hn m hm n hn'
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, mem_closure_iff_seq_limit.mpr ⟨fun n => (p n).val, fun n => (p n).property, ?_⟩⟩
  exact (show Tendsto (fun n => (p n).val.1) atTop (𝓝 x) by
    simpa only [hp] using hx).prodMk_nhds hy

/-! ## C. Modular conjugation -/

private lemma mem_closure_analyticPairs (x : ω.extend.GNS) :
    (x, h.modularConjugation x) ∈ closure (analyticPairs τ β ω) :=
  Classical.epsilon_spec (h.exists_mem_closure x)

private lemma eq_of_mem_closure_analyticPairs {x y : ω.extend.GNS}
    (hp : (x, y) ∈ closure (analyticPairs τ β ω)) : h.modularConjugation x = y :=
  dist_eq_zero.mp ((h.dist_of_mem_closure (h.mem_closure_analyticPairs x) hp).trans (dist_self x))

/-- Modular conjugation sends the GNS vector of an analytic operator’s adjoint to
the vector of the operator evolved halfway across the KMS strip. -/
lemma modularConjugation_apply_star {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) : h.modularConjugation (π₀ (star A) Ω) = π₀ (f δ) Ω :=
  h.eq_of_mem_closure_analyticPairs (subset_closure ⟨A, f, hf, ha, rfl⟩)

/-- Modular conjugation fixes the equilibrium state vector. -/
@[simp] lemma modularConjugation_one : h.modularConjugation Ω = Ω := by
  simpa using h.modularConjugation_apply_star (A := 1) (differentiable_const 1)
    (fun t => (map_one (τ t)).symm)

/-- Modular conjugation is an involution. -/
@[simp] lemma modularConjugation_modularConjugation (x : ω.extend.GNS) :
    h.modularConjugation (h.modularConjugation x) = x :=
  h.eq_of_mem_closure_analyticPairs (Set.MapsTo.closure (f := Prod.swap)
    (fun _ hp => swap_mem_analyticPairs hp) continuous_swap (h.mem_closure_analyticPairs x))

/-- Modular conjugation reverses the arguments of the GNS inner product. -/
@[simp] lemma inner_modularConjugation (x y : ω.extend.GNS) :
    ⟪h.modularConjugation x, h.modularConjugation y⟫_ℂ = ⟪y, x⟫_ℂ :=
  h.inner_of_mem_closure (h.mem_closure_analyticPairs x) (h.mem_closure_analyticPairs y)

lemma isometry_modularConjugation : Isometry h.modularConjugation :=
  Isometry.of_dist_eq fun x y =>
    h.dist_of_mem_closure (h.mem_closure_analyticPairs x) (h.mem_closure_analyticPairs y)

@[fun_prop] lemma continuous_modularConjugation : Continuous h.modularConjugation :=
  h.isometry_modularConjugation.continuous

lemma inner_modularConjugation_left (x y : ω.extend.GNS) :
    ⟪h.modularConjugation x, y⟫_ℂ = ⟪h.modularConjugation y, x⟫_ℂ := by
  simpa using h.inner_modularConjugation x (h.modularConjugation y)

@[simp] lemma modularConjugation_add (x y : ω.extend.GNS) :
    h.modularConjugation (x + y) = h.modularConjugation x + h.modularConjugation y := by
  apply ext_inner_right ℂ
  intro z
  rw [inner_add_left, h.inner_modularConjugation_left, inner_add_right,
    h.inner_modularConjugation_left x, h.inner_modularConjugation_left y]

@[simp] lemma modularConjugation_smul (c : ℂ) (x : ω.extend.GNS) :
    h.modularConjugation (c • x) = star c • h.modularConjugation x := by
  apply ext_inner_right ℂ
  intro z
  rw [inner_smul_left, h.inner_modularConjugation_left, inner_smul_right,
    h.inner_modularConjugation_left x, star_def, starRingEnd_self_apply]

local notation "J" => h.modularConjugation

variable {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

lemma commute_modularConjugation_of_inner_half_shift (hs : IsSelfAdjoint T)
    (hi : ∀ (A B : 𝒜) (f g : ℂ → 𝒜), Differentiable ℂ f → (∀ t : ℝ, f t = τ t A) →
      Differentiable ℂ g → (∀ t : ℝ, g t = τ t B) →
      ⟪π₀ (f δ) Ω, T (π₀ (g δ) Ω)⟫_ℂ = ⟪π₀ (star B) Ω, T (π₀ (star A) Ω)⟫_ℂ) :
    Function.Commute T J := by
  intro x
  apply ext_inner_left ℂ
  intro y
  obtain ⟨A, hy⟩ := (show Function.Surjective J from
    fun z => ⟨J z, h.modularConjugation_modularConjugation z⟩) y
  rw [← hy, h.inner_modularConjugation, ← ContinuousLinearMap.adjoint_inner_right T x,
    hs.adjoint_eq]
  have hd := denseRange_fst (τ := τ) (β := β) (ω := ω)
  refine hd.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro q
  obtain ⟨B, f, hf, hb, ep⟩ := p.property
  obtain ⟨C, g, hg, hc, eq⟩ := q.property
  have hp : π₀ (star B) Ω = p.val.1 := congrArg Prod.fst ep
  have hq : π₀ (star C) Ω = q.val.1 := congrArg Prod.fst eq
  rw [← hp, ← hq, h.modularConjugation_apply_star hf hb, h.modularConjugation_apply_star hg hc]
  exact hi B C f g hf hb hg hc

variable {ρ : (ofCStarAlgebra 𝒜).State} {p : ℂ}

/-- A self-adjoint operator in the GNS commutant of a KMS state commutes with its
modular conjugation if it represents a multiple of another equilibrium state
at the same inverse temperature. -/
lemma commute_modularConjugation_of_isKMSState (hs : IsSelfAdjoint T)
    (hc : ∀ A, Commute T (π₀ A)) (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A)
    (hr : τ.IsKMSState β ρ) : Function.Commute T h.modularConjugation := by
  apply h.commute_modularConjugation_of_inner_half_shift hs
  intro A B f g hf ha hg hb
  rw [State.inner_eq_mul_inner_of_commute hc he, State.inner_eq_mul_inner_of_commute hc he,
    hr.inner_half_shift hf ha hg hb]

/-! ## D. The commutant and separation -/

/-- Conjugation by the modular conjugation turns a represented analytic operator
into right multiplication by its adjoint evolved halfway across the KMS strip. -/
lemma modularConjugation_star_apply {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) (B : 𝒜) :
    J (π₀ (star A) (J (π₀ B Ω))) = π₀ B (π₀ (f δ) Ω) := by
  have hc : Continuous (fun C => π₀ C Ω) := (map_continuous π₀).clm_apply continuous_const
  refine τ.dense_isEntireAnalytic.denseRange_subtypeVal.induction_on B
    (isClosed_eq (h.continuous_modularConjugation.comp ((π₀ (star A)).continuous.comp
      (h.continuous_modularConjugation.comp hc)))
      ((map_continuous π₀).clm_apply continuous_const)) ?_
  rintro ⟨C, hC⟩
  obtain ⟨g, hg, hb⟩ := IsEntireAnalytic.star hC
  have he : J (π₀ C Ω) = π₀ (g δ) Ω := by
    simpa only [star_star] using h.modularConjugation_apply_star hg hb
  obtain ⟨k, hk, hkt, hkδ⟩ := exists_star_half_shift (β := β) hg hb
  have hm := h.modularConjugation_apply_star (A := star (g δ) * A)
    (hk.mul hf) (fun t => by simp only [Pi.mul_apply, hkt, ha, map_mul])
  simp only [Pi.mul_apply, hkδ, star_mul, star_star, map_mul] at hm
  exact (congrArg (fun x => J (π₀ (star A) x)) he).trans hm

open ContinuousLinearMapWOT

/-- The equilibrium vector separates the weak operator closure of the GNS algebra (Bratteli and
Robinson, Volume 2, §5.3 [ref: bratteli_robinson_2]). -/
lemma eq_zero_of_mem_gnsWeakClosure_apply_one {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}
    (ht : ofCLM T ∈ ω.gnsWeakClosure) (hz : T Ω = 0) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hd := denseRange_fst (τ := τ) (β := β) (ω := ω)
  refine hd.induction_on x (isClosed_eq T.continuous continuous_const) ?_
  intro p
  obtain ⟨A, f, hf, ha, he⟩ := swap_mem_analyticPairs p.property
  have hp : π₀ (f δ) Ω = p.val.1 := congrArg Prod.snd he
  rw [← hp]
  apply ext_inner_left ℂ
  intro y
  rw [State.mem_gnsWeakClosure_iff] at ht
  have hk : ⟪y, T (π₀ (f δ) Ω)⟫_ℂ = ⟪J ((π₀ (star A)).adjoint (J y)), T Ω⟫_ℂ := by
    refine closure_minimal (t := {S : ω.extend.GNS →WOT[ℂ] ω.extend.GNS |
      ⟪y, S (π₀ (f δ) Ω)⟫_ℂ = ⟪J ((π₀ (star A)).adjoint (J y)), S Ω⟫_ℂ}) ?_
      (isClosed_eq (continuous_inner_apply continuous_id _ _)
        (continuous_inner_apply continuous_id _ _)) ht
    rintro _ ⟨B, rfl⟩
    simp only [Set.mem_ofPred_eq, ofCLM_apply]
    rw [← h.modularConjugation_star_apply hf ha, h.inner_modularConjugation_left,
      ContinuousLinearMap.adjoint_inner_right]
    simpa using h.inner_modularConjugation (J y) (π₀ (star A) (J (π₀ B Ω)))
  simpa [hz] using hk

end CStarDynamicalSystem.IsKMSState
