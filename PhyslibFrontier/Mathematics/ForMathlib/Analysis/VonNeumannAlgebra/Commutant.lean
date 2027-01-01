/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Star.Subalgebra
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.InnerProductSpace.Amplification
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Complex.Module

/-!
# Commutants of ⋆-algebras of bounded operators

## i. Overview

The commutant of a set of bounded operators consists of the operators commuting with all of them.
Von Neumann's density theorem says that an operator commuting with the commutant of a unital
⋆-algebra `M` is a limit of elements of `M` in the weak operator topology.

The commutation criterion decides when two commuting ⋆-algebras `M` and `N` have
commutants that commute with each other. It asks for a vector `Ω` that is cyclic for `M`. It also
asks that zero is the only vector whose inner product with every `a Ω` and every `Complex.I • b Ω`
has zero real part, for `a` and `b` self-adjoint in `M` and `N`.

## ii. Key results

- `StarSubalgebra.vonNeumann_density_theorem` : the density theorem.
- `StarSubalgebra.commute_of_mem_centralizer_of_cyclic` : the commutation criterion.
- `ContinuousLinearMap.amplification` : the amplification used for finite families of vectors.

## iii. Table of contents

- A. The density theorem
- B. The commutation criterion

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.4.2, Theorem 2.4.11](https://doi.org/10.1007/978-3-662-02520-8_2) (the bicommutant
  theorem). [ref: bratteli_robinson_1]
* R. Longo and V. Morinelli, An entropy bound due to symmetries,
  [arXiv:2401.02345, Section 2](https://arxiv.org/html/2401.02345v1#S2), for the double
  complement `H'' = H` of a closed real subspace. [ref: longo_morinelli_entropy_bound]
-/

@[expose] public section

namespace StarSubalgebra

open ContinuousLinearMap ContinuousLinearMapWOT Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M N : StarSubalgebra ℂ (H →L[ℂ] H))

/-! ## A. The density theorem -/

section Orbit

variable {ι : Type*} [Fintype ι]

/-- The closed subspace generated from a family of vectors by the amplifications of the elements
of a ⋆-algebra. -/
private noncomputable def orbitClosure (x : ι → H) : Submodule ℂ (PiLp 2 (fun _ : ι => H)) :=
  (M.toSubalgebra.toSubmodule.map (ContinuousLinearMap.amplificationOrbit x)).topologicalClosure

private instance (x : ι → H) : CompleteSpace (M.orbitClosure x) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private lemma toLp_mem_orbitClosure (x : ι → H) : WithLp.toLp 2 x ∈ M.orbitClosure x :=
  subset_closure ⟨1, one_mem M, rfl⟩

/-- The amplification of an element of a ⋆-algebra maps the closed subspace generated from a family
of vectors by the amplifications of the elements of the algebra into itself. -/
private lemma amplification_mem_orbitClosure {b : H →L[ℂ] H} (hb : b ∈ M) (x : ι → H)
    {v : PiLp 2 (fun _ : ι => H)} (hv : v ∈ M.orbitClosure x) :
    amplification ι b v ∈ M.orbitClosure x := by
  refine map_mem_closure (amplification ι b).continuous hv ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨b * a, M.mul_mem hb ha, rfl⟩

/-- The orthogonal projection onto the closed subspace generated from a family of vectors by the
amplifications of the elements of a ⋆-algebra commutes with the amplification of every element of
the algebra. -/
private lemma commute_starProjection_orbitClosure_amplification {b : H →L[ℂ] H} (hb : b ∈ M)
    (x : ι → H) :
    Commute (M.orbitClosure x).starProjection (amplification ι b) := by
  refine ((M.orbitClosure x).isIdempotentElem_starProjection.commute_iff).mpr ⟨?_, ?_⟩
  · rw [Submodule.range_starProjection]
    exact fun v hv => M.amplification_mem_orbitClosure hb x hv
  · rw [Submodule.ker_starProjection]
    intro v hv
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    rw [ContinuousLinearMap.coe_coe, ← adjoint_inner_left, adjoint_amplification]
    exact Submodule.inner_right_of_mem_orthogonal
      (M.amplification_mem_orbitClosure (star_mem hb) x hu) hv

/-- An operator on families of vectors that commutes with the amplifications of the elements of a
⋆-algebra also commutes with the amplification of every element of its bicommutant. -/
lemma commute_amplification_of_mem_centralizer_centralizer {S : H →L[ℂ] H}
    (hS : S ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))))
    {Q : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)}
    (hQ : ∀ b ∈ M, Commute Q (amplification ι b)) : Commute Q (amplification ι S) := by
  classical
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)
  let single (j : ι) : H →L[ℂ] PiLp 2 (fun _ : ι => H) :=
    e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℂ (fun _ : ι => H) j
  let P (i j : ι) : H →L[ℂ] H := PiLp.proj 2 (fun _ : ι => H) i ∘L Q ∘L single j
  have hsum (v : PiLp 2 (fun _ : ι => H)) (i : ι) : Q v i = ∑ j, P i j (v j) := by
    have hv : v = ∑ j, single j (v j) := by
      apply e.injective
      rw [map_sum]
      exact (Finset.univ_sum_single (e v)).symm
    conv_lhs => rw [hv, map_sum]
    exact map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => H) i) _ _
  have hsingle (b : H →L[ℂ] H) (j : ι) (y : H) :
      single j (b y) = amplification ι b (single j y) := by
    apply e.injective
    funext i
    exact (Pi.apply_single (fun _ => b) (fun _ => map_zero b) j y i).symm
  have hPM (i j : ι) : P i j ∈ Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    refine ContinuousLinearMap.ext fun y => ?_
    have h := DFunLike.congr_fun (hQ b hb).eq (single j y)
    simp only [mul_apply_eq_comp] at h
    simp only [P, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, PiLp.proj_apply, hsingle, h,
      amplification_apply]
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
  simp only [mul_apply_eq_comp, amplification_apply]
  rw [hsum, hsum, map_sum]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (hS _ (hPM i j)) (v j)

end Orbit

/-- An operator in the bicommutant of a ⋆-algebra can be approximated by elements of the algebra
on any finite family of vectors at once. -/
lemma exists_dist_lt_of_mem_centralizer_centralizer {S : H →L[ℂ] H}
    (hS : S ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))))
    {ι : Type*} [Fintype ι] (x : ι → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ M, ∀ i, dist (S (x i)) (a (x i)) < ε := by
  have hSx : amplification ι S (WithLp.toLp 2 x) ∈ M.orbitClosure x := by
    rw [← Submodule.starProjection_eq_self_iff]
    exact (DFunLike.congr_fun (M.commute_amplification_of_mem_centralizer_centralizer hS
      fun b hb => M.commute_starProjection_orbitClosure_amplification hb x).eq _).trans
      (congrArg (amplification ι S)
        (Submodule.starProjection_eq_self_iff.mpr (M.toLp_mem_orbitClosure x)))
  obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hSx ε hε
  refine ⟨a, ha, fun i => lt_of_le_of_lt ?_ hdist⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le
    (amplification ι S (WithLp.toLp 2 x) - ContinuousLinearMap.amplificationOrbit x a) i

/-- **Von Neumann's density theorem** says that every operator in the bicommutant of a ⋆-algebra
lies in the closure of the algebra in the weak operator topology. -/
lemma vonNeumann_density_theorem {S : H →L[ℂ] H}
    (hS : S ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ofCLM S ∈ closure (ofCLM '' (M : Set (H →L[ℂ] H))) := by
  classical
  have h (p : ℕ × Finset H) : ∃ a ∈ M, ∀ y : p.2, dist (S y) (a y) < 1 / (p.1 + 1) :=
    M.exists_dist_lt_of_mem_centralizer_centralizer hS (fun y : p.2 => (y : H))
      Nat.one_div_pos_of_nat
  choose a ha hd using h
  have hlim (y : H) : Tendsto (fun p => a p y) atTop (𝓝 (S y)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨(n, {y}), fun p hp => ?_⟩
    rw [dist_comm]
    exact (hd p ⟨y, hp.2 (Finset.mem_singleton_self y)⟩).trans_le
      ((Nat.one_div_le_one_div hp.1).trans hn.le)
  refine mem_closure_of_tendsto (f := fun p => ofCLM (a p)) (b := atTop) ?_
    (Eventually.of_forall fun p => ⟨a p, ha p, rfl⟩)
  exact tendsto_iff_forall_inner_apply_tendsto.mpr fun y z => tendsto_const_nhds.inner (hlim y)

/-! ## B. The commutation criterion -/

/-- The real subspace of the vectors `b Ω`, for `b` a self-adjoint element of a ⋆-algebra and `Ω` a
fixed vector. -/
private def selfAdjointOrbit (Ω : H) : Submodule ℝ H where
  carrier := {v | ∃ b ∈ N, IsSelfAdjoint b ∧ b Ω = v}
  zero_mem' := ⟨0, zero_mem N, IsSelfAdjoint.zero _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨b, hb, hbs, rfl⟩ ⟨c, hc, hcs, rfl⟩
    exact ⟨b + c, add_mem hb hc, hbs.add hcs, rfl⟩
  smul_mem' := by
    rintro r _ ⟨b, hb, hbs, rfl⟩
    exact ⟨(r : ℂ) • b, SMulMemClass.smul_mem _ hb,
      ((IsSelfAdjoint.all r).algebraMap ℂ).smul hbs, rfl⟩

variable {M N} {Ω : H}

private lemma mem_selfAdjointOrbit {b : H →L[ℂ] H} (hb : b ∈ N) (hbs : IsSelfAdjoint b) :
    b Ω ∈ N.selfAdjointOrbit Ω :=
  ⟨b, hb, hbs, rfl⟩

/-- If the inner product of a vector `y` with `b Ω` is real for a fixed vector `Ω` and every
self-adjoint `b` in a ⋆-algebra, then so is its inner product with every vector in the closure of
the real span of these `b Ω`. -/
private lemma inner_comm_of_mem_closure_selfAdjointOrbit {y w : H}
    (hy : ∀ b ∈ N, IsSelfAdjoint b → ⟪y, b Ω⟫_ℂ = ⟪b Ω, y⟫_ℂ)
    (hw : w ∈ (N.selfAdjointOrbit Ω).topologicalClosure) : ⟪y, w⟫_ℂ = ⟪w, y⟫_ℂ := by
  refine closure_minimal (t := {w | ⟪y, w⟫_ℂ = ⟪w, y⟫_ℂ}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hw
  rintro _ ⟨b, hb, hbs, rfl⟩
  exact hy b hb hbs

private lemma inner_apply_comm {s t : H →L[ℂ] H} (hs : IsSelfAdjoint s)
    (ht : IsSelfAdjoint t) (hc : Commute s t) (Ω : H) : ⟪s Ω, t Ω⟫_ℂ = ⟪t Ω, s Ω⟫_ℂ := by
  rw [← adjoint_inner_right s, ← adjoint_inner_right t, hs.adjoint_eq, ht.adjoint_eq]
  exact congrArg (inner ℂ Ω) (DFunLike.congr_fun hc.eq Ω)

private lemma inner_apply_comm_of_mem_centralizer
    (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hd : ∀ v : H, (∀ a ∈ M, IsSelfAdjoint a → (⟪v, a Ω⟫_ℂ).re = 0) →
      (∀ b ∈ N, IsSelfAdjoint b → (⟪v, Complex.I • b Ω⟫_ℂ).re = 0) → v = 0)
    {x z : H →L[ℂ] H} (hx : ∀ a ∈ M, Commute a x) (hxs : IsSelfAdjoint x)
    (hz : ∀ b ∈ N, Commute b z) (hzs : IsSelfAdjoint z) : ⟪z Ω, x Ω⟫_ℂ = ⟪x Ω, z Ω⟫_ℂ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let W := (N.selfAdjointOrbit Ω).topologicalClosure
  have : CompleteSpace W := (N.selfAdjointOrbit Ω).isClosed_topologicalClosure.completeSpace_coe
  have hW (y : H) (hy : ∀ b ∈ N, IsSelfAdjoint b → ⟪y, b Ω⟫_ℂ = ⟪b Ω, y⟫_ℂ) :
      ∀ w ∈ W, ⟪y, w⟫_ℂ = ⟪w, y⟫_ℂ := fun w hw => inner_comm_of_mem_closure_selfAdjointOrbit hy hw
  have hxW : x Ω ∈ W := by
    let v := x Ω - W.starProjection (x Ω)
    have hv : Complex.I • v = 0 := by
      refine hd _ (fun a ha has => ?_) (fun b hb hbs => ?_)
      · have h1 : ⟪a Ω, x Ω⟫_ℂ = ⟪x Ω, a Ω⟫_ℂ := inner_apply_comm has hxs (hx a ha) Ω
        have h2 : ⟪a Ω, W.starProjection (x Ω)⟫_ℂ = ⟪W.starProjection (x Ω), a Ω⟫_ℂ :=
          hW _ (fun b hb hbs => inner_apply_comm has hbs (hMN a ha b hb) Ω) _
            (W.starProjection_apply_mem _)
        have h3 : (starRingEnd ℂ) ⟪v, a Ω⟫_ℂ = ⟪v, a Ω⟫_ℂ := by
          rw [inner_conj_symm]
          simp only [v, inner_sub_left, inner_sub_right, h1, h2]
        rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re,
          Complex.conj_eq_iff_im.mp h3, neg_zero, neg_zero]
      · rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul,
          Complex.I_mul_I, neg_neg, one_mul]
        exact W.starProjection_inner_eq_zero (x Ω) (b Ω)
          (subset_closure (mem_selfAdjointOrbit hb hbs))
    rw [← Submodule.starProjection_eq_self_iff]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left Complex.I_ne_zero)).symm
  exact hW _ (fun b hb hbs => inner_apply_comm hzs hbs (hz b hb).symm Ω) _ hxW

private lemma inner_apply_apply_comm_of_mem_centralizer
    (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hd : ∀ v : H, (∀ a ∈ M, IsSelfAdjoint a → (⟪v, a Ω⟫_ℂ).re = 0) →
      (∀ b ∈ N, IsSelfAdjoint b → (⟪v, Complex.I • b Ω⟫_ℂ).re = 0) → v = 0)
    (x : centralizer ℂ (M : Set (H →L[ℂ] H))) (z : centralizer ℂ (N : Set (H →L[ℂ] H))) :
    ⟪Ω, x.1 (z.1 Ω)⟫_ℂ = ⟪Ω, z.1 (x.1 Ω)⟫_ℂ := by
  refine ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul (c := Complex.I)
    (f := fun x : centralizer ℂ (M : Set (H →L[ℂ] H)) => ⟪Ω, x.1 (z.1 Ω)⟫_ℂ)
    (g := fun x => ⟪Ω, z.1 (x.1 Ω)⟫_ℂ) (fun _ _ => by simp [inner_add_right])
    (fun _ _ => by simp [inner_add_right]) (fun _ => by simp [inner_smul_right])
    (fun _ => by simp [inner_smul_right]) (fun x hx => ?_) x
  refine ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul (c := Complex.I)
    (f := fun z : centralizer ℂ (N : Set (H →L[ℂ] H)) => ⟪Ω, x.1 (z.1 Ω)⟫_ℂ)
    (g := fun z => ⟪Ω, z.1 (x.1 Ω)⟫_ℂ) (fun _ _ => by simp [inner_add_right])
    (fun _ _ => by simp [inner_add_right]) (fun _ => by simp [inner_smul_right])
    (fun _ => by simp [inner_smul_right]) (fun z hz => ?_) z
  have hxs : IsSelfAdjoint x.1 := hx.map (centralizer ℂ (M : Set (H →L[ℂ] H))).subtype
  have hzs : IsSelfAdjoint z.1 := hz.map (centralizer ℂ (N : Set (H →L[ℂ] H))).subtype
  have h := inner_apply_comm_of_mem_centralizer hMN hd
    (fun a => commute_of_mem_centralizer_coe x.2) hxs (fun b => commute_of_mem_centralizer_coe z.2)
    hzs
  rw [← adjoint_inner_right z.1, ← adjoint_inner_right x.1, hzs.adjoint_eq, hxs.adjoint_eq] at h
  exact h.symm

/-- The commutants of two commuting ⋆-algebras commute under a condition on a vector that is cyclic
for the first algebra. -/
lemma commute_of_mem_centralizer_of_cyclic (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hc : Dense ((fun a : H →L[ℂ] H => a Ω) '' M))
    (hd : ∀ v : H, (∀ a ∈ M, IsSelfAdjoint a → (⟪v, a Ω⟫_ℂ).re = 0) →
      (∀ b ∈ N, IsSelfAdjoint b → (⟪v, Complex.I • b Ω⟫_ℂ).re = 0) → v = 0)
    {x y : H →L[ℂ] H} (hx : x ∈ Set.centralizer (M : Set (H →L[ℂ] H)))
    (hy : y ∈ Set.centralizer (N : Set (H →L[ℂ] H))) : Commute x y := by
  have hx' := mem_centralizer_of_mem_centralizer_coe hx
  have hy' := mem_centralizer_of_mem_centralizer_coe hy
  have hMN' (a : H →L[ℂ] H) (ha : a ∈ M) : a ∈ centralizer ℂ (N : Set _) :=
    mem_centralizer_of_mem_centralizer_coe fun b hb => (hMN a ha b hb).symm.eq
  have key (a : H →L[ℂ] H) (ha : a ∈ M) (c : H →L[ℂ] H) (hcM : c ∈ M) :
      ⟪a Ω, x (y (c Ω))⟫_ℂ = ⟪a Ω, y (x (c Ω))⟫_ℂ := by
    have h := inner_apply_apply_comm_of_mem_centralizer hMN hd ⟨x, hx'⟩
      ⟨_, mul_mem (mul_mem (hMN' _ (star_mem ha)) hy') (hMN' c hcM)⟩
    have h1 : c (x Ω) = x (c Ω) := DFunLike.congr_fun (commute_of_mem_centralizer_coe hx' hcM).eq Ω
    have h2 (v : H) : x (star a v) = star a (x v) :=
      (DFunLike.congr_fun (commute_of_mem_centralizer_coe hx' (star_mem ha)).eq v).symm
    simp only [mul_apply_eq_comp, h1, h2] at h
    simp only [star_eq_adjoint, adjoint_inner_right] at h
    exact h
  refine ContinuousLinearMap.ext fun w => ?_
  refine closure_minimal (t := {w | x (y w) = y (x w)}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) (hc w)
  rintro _ ⟨c, hcM, rfl⟩
  exact Dense.eq_of_inner_right ℂ hc fun _ ⟨a, ha, h⟩ => h ▸ key a ha c hcM

end StarSubalgebra
