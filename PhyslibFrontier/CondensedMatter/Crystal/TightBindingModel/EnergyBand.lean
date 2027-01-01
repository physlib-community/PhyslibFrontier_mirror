/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.TightBindingModel.BlochHamiltonian
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.FirstBrillouinZone
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
/-!

# Energy bands of a tight-binding model

## i. Overview

Each site in the unit cell contributes one band. At a fixed wave vector the band energies are
ordered from highest to lowest. Equal energies occupy separate slots in this list. Band indices
thus track energy order rather than a particular choice of eigenvectors through a crossing.

The bands give exactly the energies of nonzero Bloch waves solving the stationary Schrödinger
equation. It suffices to compute them in the first Brillouin zone.
For real hopping amplitudes,
opposite wave vectors have the same band energies.

Each band varies continuously with the wave vector. In a space-filling crystal with reciprocal
primitive vectors, the first Brillouin zone is compact. So each band attains its highest and its
lowest energy, and the bands are bounded.

## ii. Key results

- `Crystal.TightBindingModel.energyBand` : the energy of a band at a wave vector.
- `Crystal.TightBindingModel.mem_range_energyBand_iff` : the energies of stationary Bloch waves.
- `Crystal.TightBindingModel.exists_mem_firstBrillouinZone_energyBand_eq` : reduction to the zone.
- `Crystal.TightBindingModel.energyBand_neg_of_conj_matrixElement_eq` : spinless time reversal.
- `Crystal.TightBindingModel.continuous_energyBand` : each band varies continuously with the wave
  vector.
- `Crystal.TightBindingModel.exists_forall_energyBand_le` : each band attains its highest energy.
- `Crystal.TightBindingModel.exists_forall_le_energyBand` : each band attains its lowest energy.

## iii. Table of contents

- A. Ordered bands
- B. The energies of stationary Bloch waves
- C. Periodicity and time reversal
- D. Sum and product of band energies
- E. Band degeneracy
- F. Continuity and band extrema

## iv. References

* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapters 8 and 10 (Bloch states and
  the tight-binding method). [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.TightBindingModel

open scoped ComplexConjugate Matrix

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : TightBindingModel C) (R : Embedding C E) [Fintype C.UnitCell] [DecidableEq C.UnitCell]

/-! ## A. Ordered bands -/

/-- The energy bands at wave vector `k`, in decreasing order with multiplicity.
Band zero is the highest band for a nonempty cell. -/
noncomputable def energyBand (k : E) : Fin (Fintype.card C.UnitCell) → ℝ :=
  (T.isHermitian_blochHamiltonian R k).eigenvalues₀

/-- Increasing the band index cannot increase the energy at a fixed wave vector. -/
lemma energyBand_antitone (k : E) : Antitone (T.energyBand R k) :=
  (T.isHermitian_blochHamiltonian R k).eigenvalues₀_antitone

lemma energyBand_eq_eigenvalues_comp (k : E) :
    T.energyBand R k = (T.isHermitian_blochHamiltonian R k).eigenvalues ∘
      (Fintype.equivOfCardEq (Fintype.card_fin _)) := by
  funext i
  simp [Matrix.IsHermitian.eigenvalues, energyBand]

/-- Two wave vectors agree in every band exactly when their Bloch Hamiltonians have the same
characteristic polynomial. -/
lemma energyBand_eq_iff_charpoly_eq {k k' : E} :
    T.energyBand R k = T.energyBand R k' ↔
      (T.blochHamiltonian R k).charpoly = (T.blochHamiltonian R k').charpoly := by
  rw [energyBand_eq_eigenvalues_comp, energyBand_eq_eigenvalues_comp,
    ← Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff (T.isHermitian_blochHamiltonian R k)
      (T.isHermitian_blochHamiltonian R k')]
  exact (Equiv.surjective _).injective_comp_right.eq_iff

/-! ## B. The energies of stationary Bloch waves -/

/-- The real spectrum of the Bloch Hamiltonian consists of the band energies. -/
lemma spectrum_real_blochHamiltonian_eq_range_energyBand (k : E) :
    spectrum ℝ (T.blochHamiltonian R k) = Set.range (T.energyBand R k) := by
  rw [(T.isHermitian_blochHamiltonian R k).spectrum_real_eq_range_eigenvalues,
    energyBand_eq_eigenvalues_comp, EquivLike.range_comp]

/-- The complex spectrum of the Bloch Hamiltonian consists of the real band energies. -/
lemma spectrum_blochHamiltonian_eq_image_range_energyBand (k : E) :
    spectrum ℂ (T.blochHamiltonian R k) = Complex.ofReal '' Set.range (T.energyBand R k) := by
  rw [(T.isHermitian_blochHamiltonian R k).spectrum_eq_image_range,
    energyBand_eq_eigenvalues_comp, EquivLike.range_comp]
  rfl

/-- A complex number is a band energy exactly when it is the energy of a nonzero stationary
Bloch wave at the given wave vector. -/
lemma mem_image_range_energyBand_iff {k : E} {ε : ℂ} :
    ε ∈ Complex.ofReal '' Set.range (T.energyBand R k) ↔
      ∃ u, R.blochWave k u ≠ 0 ∧ T.hamiltonian (R.blochWave k u) = ε • R.blochWave k u := by
  rw [← spectrum_blochHamiltonian_eq_image_range_energyBand, ← Matrix.spectrum_mulVecLin,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  simp_rw [T.hamiltonian_blochWave_eq_smul_iff R, map_ne_zero_iff _ (R.blochWave_injective k)]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.exists_hasEigenvector
    exact ⟨u, hu.2, hu.apply_eq_smul⟩
  · rintro ⟨u, hu, he⟩
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨u, Module.End.mem_eigenspace_iff.mpr he, hu⟩

/-- A real energy belongs to a band exactly when a nonzero stationary Bloch wave has that
energy at the given wave vector. -/
lemma mem_range_energyBand_iff {k : E} {ε : ℝ} :
    ε ∈ Set.range (T.energyBand R k) ↔
      ∃ u, R.blochWave k u ≠ 0 ∧ T.hamiltonian (R.blochWave k u) = (ε : ℂ) • R.blochWave k u := by
  rw [← mem_image_range_energyBand_iff]
  simp

/-- Each band energy is attained by a nonzero stationary Bloch wave. -/
lemma exists_blochWave_ne_zero_hamiltonian_eq_energyBand_smul (k : E)
    (i : Fin (Fintype.card C.UnitCell)) :
    ∃ u, R.blochWave k u ≠ 0 ∧
      T.hamiltonian (R.blochWave k u) = (T.energyBand R k i : ℂ) • R.blochWave k u :=
  (T.mem_range_energyBand_iff R).mp ⟨i, rfl⟩

/-! ## C. Periodicity and time reversal -/

/-- Adding a reciprocal lattice vector to the wave vector preserves each band energy. -/
lemma energyBand_add_of_mem_reciprocalLattice (k : E) {g : E} (hg : g ∈ R.reciprocalLattice) :
    T.energyBand R (k + g) = T.energyBand R k := by
  rw [energyBand_eq_iff_charpoly_eq, T.blochHamiltonian_add_of_mem_reciprocalLattice R k hg]

/-- Wave vectors with identical Bloch phases agree in every band. -/
lemma energyBand_eq_of_blochPhase_eq {k k' : E} (h : R.blochPhase k = R.blochPhase k') :
    T.energyBand R k = T.energyBand R k' := by
  have hg := (R.blochPhase_eq_blochPhase_iff).mp h
  simpa using T.energyBand_add_of_mem_reciprocalLattice R k' hg

/-- Every wave vector agrees in all bands with a wave vector in the first Brillouin zone. -/
lemma exists_mem_firstBrillouinZone_energyBand_eq [FiniteDimensional ℝ E] (k : E) :
    ∃ k' ∈ R.firstBrillouinZone, T.energyBand R k' = T.energyBand R k := by
  obtain ⟨k', hk', h⟩ := R.exists_mem_firstBrillouinZone_blochPhase_eq k
  exact ⟨k', hk', T.energyBand_eq_of_blochPhase_eq R h⟩

/-- For a real-space tight-binding Hamiltonian with real matrix elements, each band has equal
energies at opposite wave vectors. -/
lemma energyBand_neg_of_conj_matrixElement_eq
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y) (k : E) :
    T.energyBand R (-k) = T.energyBand R k := by
  rw [energyBand_eq_iff_charpoly_eq, T.blochHamiltonian_neg_eq_transpose_of_conj_matrixElement_eq
    R h, Matrix.charpoly_transpose]

/-! ## D. Sum and product of band energies -/

/-- The sum of the band energies is the trace of the Bloch Hamiltonian. -/
lemma sum_energyBand_eq_trace (k : E) :
    ∑ i, (T.energyBand R k i : ℂ) = (T.blochHamiltonian R k).trace := by
  rw [energyBand_eq_eigenvalues_comp,
    (T.isHermitian_blochHamiltonian R k).trace_eq_sum_eigenvalues]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun _ => rfl

/-- The product of the band energies is the determinant of the Bloch Hamiltonian. -/
lemma prod_energyBand_eq_det (k : E) :
    ∏ i, (T.energyBand R k i : ℂ) = (T.blochHamiltonian R k).det := by
  rw [energyBand_eq_eigenvalues_comp,
    (T.isHermitian_blochHamiltonian R k).det_eq_prod_eigenvalues]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun _ => rfl

/-! ## E. Band degeneracy -/

/-- The roots of the characteristic polynomial of the Bloch Hamiltonian are the band energies
counted with multiplicity. -/
lemma roots_charpoly_blochHamiltonian_eq_map_energyBand (k : E) :
    (T.blochHamiltonian R k).charpoly.roots =
      Finset.univ.val.map (Complex.ofReal ∘ T.energyBand R k) :=
  (T.isHermitian_blochHamiltonian R k).roots_charpoly_eq_eigenvalues₀

/-- All band energies at a wave vector are distinct exactly when the characteristic polynomial
of the Bloch Hamiltonian has no repeated roots. -/
lemma injective_energyBand_iff_nodup_roots_charpoly (k : E) :
    Function.Injective (T.energyBand R k) ↔ (T.blochHamiltonian R k).charpoly.roots.Nodup := by
  rw [roots_charpoly_blochHamiltonian_eq_map_energyBand,
    Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  simp [Function.Injective]

/-- A repeated root of the characteristic polynomial of the Bloch Hamiltonian signals a
band degeneracy at the given wave vector. -/
lemma exists_ne_energyBand_eq_iff_not_nodup_roots_charpoly (k : E) :
    (∃ i j, i ≠ j ∧ T.energyBand R k i = T.energyBand R k j) ↔
      ¬ (T.blochHamiltonian R k).charpoly.roots.Nodup := by
  rw [← injective_energyBand_iff_nodup_roots_charpoly, Function.not_injective_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_comm

/-! ## F. Continuity and band extrema -/

/-- Each band energy varies continuously with the wave vector. -/
lemma continuous_energyBand (i : Fin (Fintype.card C.UnitCell)) :
    Continuous fun k : E => T.energyBand R k i :=
  Matrix.IsHermitian.continuous_eigenvalues₀ (T.continuous_blochHamiltonian R)
    (T.isHermitian_blochHamiltonian R) i

section

variable {ι : Type*} [Fintype ι] {B : Module.Basis ι ℤ G} {b : ι → E} [FiniteDimensional ℝ E]

/-- In a space-filling crystal with reciprocal primitive vectors, each band attains its highest
energy over all wave vectors. -/
lemma exists_forall_energyBand_le (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling)
    (i : Fin (Fintype.card C.UnitCell)) :
    ∃ k₀ : E, ∀ k, T.energyBand R k i ≤ T.energyBand R k₀ i := by
  obtain ⟨k₀, -, hk₀⟩ := (hb.isCompact_firstBrillouinZone h).exists_isMaxOn
    ⟨0, R.zero_mem_firstBrillouinZone⟩ (T.continuous_energyBand R i).continuousOn
  refine ⟨k₀, fun k => ?_⟩
  obtain ⟨k', hk', hkk'⟩ := T.exists_mem_firstBrillouinZone_energyBand_eq R k
  rw [← hkk']
  exact hk₀ hk'

/-- In a space-filling crystal with reciprocal primitive vectors, each band attains its lowest
energy over all wave vectors. -/
lemma exists_forall_le_energyBand (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling)
    (i : Fin (Fintype.card C.UnitCell)) :
    ∃ k₀ : E, ∀ k, T.energyBand R k₀ i ≤ T.energyBand R k i := by
  obtain ⟨k₀, -, hk₀⟩ := (hb.isCompact_firstBrillouinZone h).exists_isMinOn
    ⟨0, R.zero_mem_firstBrillouinZone⟩ (T.continuous_energyBand R i).continuousOn
  refine ⟨k₀, fun k => ?_⟩
  obtain ⟨k', hk', hkk'⟩ := T.exists_mem_firstBrillouinZone_energyBand_eq R k
  rw [← hkk']
  exact hk₀ hk'

end

end Physlib.CondensedMatter.Crystal.TightBindingModel
