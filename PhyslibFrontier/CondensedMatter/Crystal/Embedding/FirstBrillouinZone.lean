/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.CondensedMatter.TightBindingChain.Basic
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.BlochPhase
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.IsReciprocalBasis
public import Mathlib.Analysis.Convex.Basic
/-!

# The first Brillouin zone of a crystal

## i. Overview

Wave vectors that differ by a reciprocal lattice vector have the same Bloch phases, so they
describe the same behaviour of a wave under the translations of the crystal. The first Brillouin
zone selects the shortest of these wave vectors. It consists of the wave vectors that are at least
as close to zero as to every other point of the reciprocal lattice.

The zone is bounded by the planes that bisect the reciprocal lattice vectors. These planes are
included in the zone here. Every wave vector has the same Bloch phases as one in the zone. That
one is unique if it lies strictly closer to zero than to the other reciprocal lattice points.
Several wave vectors on the boundary can have the same Bloch phases, and they then all have the
same length. The corners of the hexagonal zone of graphene are an example.

For a chain of sites with spacing `a` the zone is the interval from `-π / a` to `π / a`. This
agrees with the Brillouin zone of Physlib's tight binding chain, which leaves out the right end of
the interval.

## ii. Key results

- `Crystal.Embedding.firstBrillouinZone` : the wave vectors at least as close to zero as to every
  other reciprocal lattice point.
- `Crystal.Embedding.mem_firstBrillouinZone_iff_inner_le` : the zone is bounded by the planes that
  bisect the reciprocal lattice vectors.
- `Crystal.Embedding.exists_mem_firstBrillouinZone_blochPhase_eq` : every wave vector has the same
  Bloch phases as a wave vector in the zone.
- `Crystal.Embedding.eq_of_forall_norm_lt_norm_sub_of_blochPhase_eq` : away from the boundary of
  the zone, the Bloch phases determine the wave vector.
- `Crystal.Embedding.IsReciprocalBasis.isCompact_firstBrillouinZone` : compactness for a
  space-filling crystal with reciprocal primitive vectors.
- `Crystal.Embedding.firstBrillouinZone_ofVectors_const` : the first Brillouin zone of a chain.

## iii. Table of contents

- A. The first Brillouin zone
- B. The shape of the zone
- C. Reducing a wave vector to the zone
- D. Uniqueness in the zone
- E. Compactness
- F. The chain

## iv. References

* L. Brillouin, Les électrons libres dans les métaux et le rôle des réflexions de Bragg,
  J. Phys. Radium 1 (1930), 377–400, pp. 386–395 (zones in momentum space bounded by
  Bragg-reflection planes), <https://doi.org/10.1051/jphysrad:01930001011037700>.
  [ref: brillouin_1930]
* F. Göhmann, Introduction to Solid State Physics, lecture L3, Section 3.3, item (ii) (the first
  Brillouin zone as the Wigner-Seitz cell of the reciprocal lattice),
  <https://arxiv.org/html/2101.01780#S3.SS3>. [ref: goehmann_solid_state_2021]
* F. Göhmann, Introduction to Solid State Physics, lecture L5, Section 5.2 (the Brillouin zone in
  one dimension), <https://arxiv.org/html/2101.01780#S5.SS2>. [ref: goehmann_solid_state_2021]
* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A (the hexagonal Brillouin zone of graphene and its corners),
  <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open scoped Real RealInnerProductSpace

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)

/-! ## A. The first Brillouin zone -/

/-- The first Brillouin zone of a crystal in space (Brillouin 1930). It consists of the wave
vectors that are at least as close to zero as to every other point of the reciprocal lattice. -/
def firstBrillouinZone : Set E := {k | ∀ g ∈ R.reciprocalLattice, ‖k‖ ≤ ‖k - g‖}

variable {R} {k k' : E}

/-- A wave vector is in the first Brillouin zone exactly when subtracting a reciprocal lattice
vector never makes it shorter. -/
lemma mem_firstBrillouinZone_iff :
    k ∈ R.firstBrillouinZone ↔ ∀ g ∈ R.reciprocalLattice, ‖k‖ ≤ ‖k - g‖ := Iff.rfl

/-- A wave vector is in the first Brillouin zone exactly when it does not lie beyond the plane that
bisects any reciprocal lattice vector. -/
lemma mem_firstBrillouinZone_iff_inner_le :
    k ∈ R.firstBrillouinZone ↔ ∀ g ∈ R.reciprocalLattice, ⟪k, g⟫ ≤ ‖g‖ ^ 2 / 2 := by
  refine forall₂_congr fun g _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-! ## B. The shape of the zone -/

variable (R) in
/-- The zero wave vector, the centre of the zone, is in the first Brillouin zone. -/
lemma zero_mem_firstBrillouinZone : (0 : E) ∈ R.firstBrillouinZone := fun g _ => by simp

/-- The first Brillouin zone contains the opposite of each of its wave vectors. -/
@[simp] lemma neg_mem_firstBrillouinZone_iff :
    -k ∈ R.firstBrillouinZone ↔ k ∈ R.firstBrillouinZone := by
  have h {q : E} (hq : q ∈ R.firstBrillouinZone) : -q ∈ R.firstBrillouinZone := fun g hg => by
    simpa [← norm_neg (-q - g), add_comm] using hq (-g) (neg_mem hg)
  exact ⟨fun hk => neg_neg k ▸ h hk, h⟩

variable (R) in
/-- The first Brillouin zone is convex. -/
lemma convex_firstBrillouinZone : Convex ℝ R.firstBrillouinZone := by
  intro k hk k' hk' s t hs ht hst
  rw [mem_firstBrillouinZone_iff_inner_le] at hk hk' ⊢
  intro g hg
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc s * ⟪k, g⟫ + t * ⟪k', g⟫
    _ ≤ s * (‖g‖ ^ 2 / 2) + t * (‖g‖ ^ 2 / 2) := by gcongr <;> simp_all
    _ = ‖g‖ ^ 2 / 2 := by rw [← add_mul, hst, one_mul]

variable (R) in
/-- The first Brillouin zone contains its boundary. -/
lemma isClosed_firstBrillouinZone : IsClosed R.firstBrillouinZone := by
  simp only [firstBrillouinZone, Set.ofPred_forall]
  exact isClosed_biInter fun g _ => isClosed_le (by fun_prop) (by fun_prop)

/-! ## C. Reducing a wave vector to the zone -/

variable (R) in
/-- Every wave vector can be moved into the first Brillouin zone by subtracting a reciprocal
lattice vector. -/
lemma exists_sub_mem_firstBrillouinZone [FiniteDimensional ℝ E] (k : E) :
    ∃ g ∈ R.reciprocalLattice, k - g ∈ R.firstBrillouinZone := by
  have := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hkg⟩ := R.isClosed_reciprocalLattice.exists_infDist_eq_dist
    ⟨0, zero_mem R.reciprocalLattice⟩ k
  refine ⟨g, hg, fun g' hg' => ?_⟩
  rw [sub_sub, ← dist_eq_norm, ← dist_eq_norm, ← hkg]
  exact Metric.infDist_le_dist_of_mem (add_mem hg hg')

variable (R) in
/-- Every wave vector has the same Bloch phases as a wave vector in the first Brillouin zone. -/
lemma exists_mem_firstBrillouinZone_blochPhase_eq [FiniteDimensional ℝ E] (k : E) :
    ∃ k' ∈ R.firstBrillouinZone, R.blochPhase k' = R.blochPhase k := by
  obtain ⟨g, hg, hkg⟩ := R.exists_sub_mem_firstBrillouinZone k
  exact ⟨k - g, hkg, R.blochPhase_sub_of_mem_reciprocalLattice k hg⟩

variable (R) in
/-- The first Brillouin zone covers all crystal momenta. -/
lemma image_mk_firstBrillouinZone [FiniteDimensional ℝ E] :
    (QuotientAddGroup.mk : E → E ⧸ R.reciprocalLattice) '' R.firstBrillouinZone = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  induction p using QuotientAddGroup.induction_on with | _ k =>
  obtain ⟨q, hq, h⟩ := R.exists_mem_firstBrillouinZone_blochPhase_eq k
  exact ⟨q, hq, QuotientAddGroup.eq_iff_sub_mem.mpr (R.blochPhase_eq_blochPhase_iff.mp h)⟩

/-! ## D. Uniqueness in the zone -/

/-- A wave vector in the first Brillouin zone is the shortest of the wave vectors with the same
Bloch phases. -/
lemma norm_le_of_mem_firstBrillouinZone_of_blochPhase_eq (hk : k ∈ R.firstBrillouinZone)
    (h : R.blochPhase k = R.blochPhase k') : ‖k‖ ≤ ‖k'‖ := by
  simpa using hk _ (R.blochPhase_eq_blochPhase_iff.1 h)

/-- Two wave vectors in the first Brillouin zone with the same Bloch phases have the same
length. -/
lemma norm_eq_of_mem_firstBrillouinZone_of_blochPhase_eq (hk : k ∈ R.firstBrillouinZone)
    (hk' : k' ∈ R.firstBrillouinZone) (h : R.blochPhase k = R.blochPhase k') : ‖k‖ = ‖k'‖ :=
  (norm_le_of_mem_firstBrillouinZone_of_blochPhase_eq hk h).antisymm
    (norm_le_of_mem_firstBrillouinZone_of_blochPhase_eq hk' h.symm)

/-- A wave vector strictly closer to zero than to every other reciprocal lattice point is the only
one in the first Brillouin zone with its Bloch phases. -/
lemma eq_of_forall_norm_lt_norm_sub_of_blochPhase_eq
    (hk : ∀ g ∈ R.reciprocalLattice, g ≠ 0 → ‖k‖ < ‖k - g‖) (hk' : k' ∈ R.firstBrillouinZone)
    (h : R.blochPhase k = R.blochPhase k') : k = k' := by
  by_contra hne
  have hlt := hk _ (R.blochPhase_eq_blochPhase_iff.1 h) (sub_ne_zero.2 hne)
  rw [sub_sub_cancel] at hlt
  exact hlt.not_ge (norm_le_of_mem_firstBrillouinZone_of_blochPhase_eq hk' h.symm)

/-! ## E. Compactness -/

section

variable {ι : Type*} [Fintype ι] {B : Module.Basis ι ℤ G} {b : ι → E}

/-- The length of a wave vector in the first Brillouin zone of a space-filling crystal
is at most half the sum of the lengths of its reciprocal primitive vectors. -/
lemma IsReciprocalBasis.norm_le_of_mem_firstBrillouinZone (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) (hk : k ∈ R.firstBrillouinZone) :
    ‖k‖ ≤ (∑ i, ‖b i‖) / 2 := by
  obtain ⟨g, hg, hkg⟩ := hb.exists_mem_reciprocalLattice_norm_sub_le h k
  exact (hk g hg).trans hkg

/-- The first Brillouin zone of a space-filling crystal with reciprocal primitive vectors
is compact. -/
lemma IsReciprocalBasis.isCompact_firstBrillouinZone (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) : IsCompact R.firstBrillouinZone := by
  obtain ⟨A, _⟩ := hb.exists_basis_vector h
  let := A.finiteDimensional_of_finite
  let := FiniteDimensional.proper_real E
  refine (isCompact_closedBall (0 : E) ((∑ i, ‖b i‖) / 2)).of_isClosed_subset
    R.isClosed_firstBrillouinZone fun k hk => ?_
  simpa [Metric.mem_closedBall] using hb.norm_le_of_mem_firstBrillouinZone h hk

end

/-! ## F. The chain -/

/-- The first Brillouin zone of a chain of sites with spacing `a` is the interval from `-π / a` to
`π / a`. -/
lemma firstBrillouinZone_ofVectors_const {a : ℝ} (ha : 0 < a) :
    (ofVectors fun _ : Fin 1 => a).firstBrillouinZone = Set.Icc (-π / a) (π / a) := by
  have hc : 0 < π / a := div_pos Real.pi_pos ha
  ext k
  simp only [mem_firstBrillouinZone_iff_inner_le, mem_reciprocalLattice_ofVectors_const_iff ha.ne',
    forall_exists_index, forall_eq_apply_imp_iff, RCLike.inner_apply', conj_trivial,
    Real.norm_eq_abs, sq_abs, Set.mem_Icc, neg_div, mul_div_assoc]
  constructor
  · intro h
    have h₁ := h 1
    have h₂ := h (-1)
    push_cast at h₁ h₂
    constructor <;> nlinarith
  · intro hk m
    have hm : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast Int.natCast_natAbs m ▸ Int.natAbs_le_self_sq m
    have hkm : k * m ≤ π / a * (m : ℝ) ^ 2 := calc
      k * m ≤ |k| * |(m : ℝ)| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ π / a * (m : ℝ) ^ 2 := mul_le_mul (abs_le.2 hk) hm (abs_nonneg _) hc.le
    nlinarith

/-- The first Brillouin zone of the lattice of a tight binding chain is the closure of the
Brillouin zone of the chain. -/
lemma firstBrillouinZone_ofVectors_tightBindingChain (T : CondensedMatter.TightBindingChain) :
    (ofVectors fun _ : Fin 1 => T.a).firstBrillouinZone = closure T.BrillouinZone := by
  have h : -π / T.a < π / T.a := div_lt_div_of_pos_right (neg_lt_self Real.pi_pos) T.a_pos
  rw [firstBrillouinZone_ofVectors_const T.a_pos, CondensedMatter.TightBindingChain.BrillouinZone,
    closure_Ico h.ne]

end Physlib.CondensedMatter.Crystal.Embedding
