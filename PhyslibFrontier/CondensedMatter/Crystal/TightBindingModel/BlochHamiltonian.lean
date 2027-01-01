/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.BlochWave
public import PhyslibFrontier.CondensedMatter.Crystal.TightBindingModel.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Instances.Matrix
/-!

# The Bloch Hamiltonian of a tight-binding model

## i. Overview

The Hamiltonian of a tight-binding model has the translation symmetry of the crystal. So it takes
each Bloch wave to a Bloch wave with the same wave vector. A Bloch wave is fixed by its amplitudes
in the reference cell. On these amplitudes the Hamiltonian acts as a finite matrix, the Bloch
Hamiltonian of the wave vector. Its entries are sums of the matrix elements of the model over all
cells, weighted with the Bloch phases of the cells.

The Schrödinger equation of an electron in the whole crystal becomes an eigenvalue problem for this
matrix. A nonzero Bloch wave has energy `ε` exactly when its amplitudes in the reference cell are an
eigenvector of the Bloch Hamiltonian with eigenvalue `ε`. As the wave vector varies, these
eigenvalues form the energy bands. Counted with multiplicity, there are as many
bands as sites in a cell. Graphene, with two sites in each cell, has two bands.

The Bloch Hamiltonian is Hermitian. It repeats with the periodicity of the reciprocal lattice. It
varies continuously with the wave vector, because each matrix element reaches only finitely many
cells.

The Bloch Hamiltonian here uses the phase of the cell of a site. Some texts use the phase of the
position of the site instead. Their matrix has the same eigenvalues. It need not repeat with the
periodicity of the reciprocal lattice.

## ii. Key results

- `Crystal.TightBindingModel.blochHamiltonian` : the Bloch Hamiltonian of a wave vector, a matrix
  on the sites of one cell.
- `Crystal.TightBindingModel.isHermitian_blochHamiltonian` : the Bloch Hamiltonian is Hermitian.
- `Crystal.TightBindingModel.blochHamiltonian_add_of_mem_reciprocalLattice` : the Bloch Hamiltonian
  repeats with the periodicity of the reciprocal lattice.
- `Crystal.TightBindingModel.continuous_blochHamiltonian` : the Bloch Hamiltonian varies
  continuously with the wave vector.
- `Crystal.TightBindingModel.hamiltonian_blochWave` : the Hamiltonian acts on Bloch waves by the
  Bloch Hamiltonian.
- `Crystal.TightBindingModel.hamiltonian_blochWave_eq_smul_iff` : the Schrödinger equation for a
  Bloch wave is the eigenvalue equation of the Bloch Hamiltonian.

## iii. Table of contents

- A. The Bloch Hamiltonian
- B. Hermiticity
- C. Periodicity and continuity in the wave vector
- D. The Schrödinger equation for Bloch waves
- E. Spinless time reversal

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eqs. (5) and (6) (the tight-binding Hamiltonian of graphene
  and its two energy bands), <https://arxiv.org/pdf/0709.1163#page=4>.
  [ref: castro_neto_graphene_2009]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 10 (the tight-binding method).
  [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.TightBindingModel

open scoped ComplexConjugate Matrix

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : TightBindingModel C) (R : Embedding C E)

/-! ## A. The Bloch Hamiltonian -/

/-- The Bloch Hamiltonian of a tight-binding model at the wave vector `k`, a matrix on the sites of
one cell. The entry of two sites is the sum over all cells of the matrix element between the first
site in the reference cell and the second site in the other cell, times the Bloch phase of that
cell. -/
noncomputable def blochHamiltonian (k : E) : Matrix C.UnitCell C.UnitCell ℂ :=
  Matrix.of fun i j => ∑ᶠ a : G, T.matrixElement (Site.ref i) ⟨a, j⟩ * R.blochPhase k a

/-- An entry of the Bloch Hamiltonian is the sum over all cells of the matrix elements times the
Bloch phases of the cells. -/
lemma blochHamiltonian_apply (k : E) (i j : C.UnitCell) :
    T.blochHamiltonian R k i j =
      ∑ᶠ a : G, T.matrixElement (Site.ref i) ⟨a, j⟩ * R.blochPhase k a := rfl

/-! ## B. Hermiticity -/

/-- The Bloch Hamiltonian is Hermitian. -/
lemma isHermitian_blochHamiltonian (k : E) : (T.blochHamiltonian R k).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, blochHamiltonian_apply, blochHamiltonian_apply,
    ← finsum_comp_equiv (Equiv.neg G)
      (f := fun a => T.matrixElement (Site.ref i) ⟨a, j⟩ * (R.blochPhase k a : ℂ))]
  refine (AddEquivClass.map_finsum (starRingAut (R := ℂ)) _).trans (finsum_congr fun a => ?_)
  have h := T.matrixElement_vadd (-a) ⟨a, i⟩ (Site.ref j)
  simp only [Site.vadd_def, neg_add_cancel, add_zero] at h
  simp [T.conj_matrixElement, ← h, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    -Circle.coe_inv]

/-! ## C. Periodicity and continuity in the wave vector -/

/-- The Bloch Hamiltonian does not change when a reciprocal lattice vector is added to the wave
vector. -/
lemma blochHamiltonian_add_of_mem_reciprocalLattice (k : E) {g : E}
    (hg : g ∈ R.reciprocalLattice) :
    T.blochHamiltonian R (k + g) = T.blochHamiltonian R k := by
  ext i j
  simp only [blochHamiltonian_apply, R.blochPhase_add_of_mem_reciprocalLattice k hg]

/-- The Bloch Hamiltonian varies continuously with the wave vector. -/
lemma continuous_blochHamiltonian : Continuous (T.blochHamiltonian R) := by
  refine continuous_matrix fun i j => ?_
  have hfin : (fun a : G => T.matrixElement (Site.ref i) ⟨a, j⟩).HasFiniteSupport :=
    Function.HasFiniteSupport.fun_comp_of_injective
      (g := fun a : G => (⟨a, j⟩ : C.Site)) (fun a b h => congrArg Site.cell h)
      (T.hasFiniteSupport_matrixElement (Site.ref i))
  have hs : ∀ k : E, Function.support
      (fun a : G => T.matrixElement (Site.ref i) ⟨a, j⟩ * (R.blochPhase k a : ℂ)) ⊆ hfin.toFinset :=
    fun k a ha => hfin.mem_toFinset.2 (left_ne_zero_of_mul ha)
  simp_rw [blochHamiltonian_apply, finsum_eq_sum_of_support_subset _ (hs _)]
  exact continuous_finsetSum _ fun a _ =>
    continuous_const.mul (continuous_subtypeVal.comp (R.continuous_blochPhase_apply a))

/-! ## D. The Schrödinger equation for Bloch waves -/

section

variable [Fintype C.UnitCell]

/-- The Hamiltonian takes a Bloch wave to the Bloch wave with the same wave vector whose amplitudes
in the reference cell are multiplied by the Bloch Hamiltonian. -/
lemma hamiltonian_blochWave (k : E) (u : C.UnitCell → ℂ) :
    T.hamiltonian (R.blochWave k u) = R.blochWave k (T.blochHamiltonian R k *ᵥ u) := by
  rw [hamiltonian_blochWave_eq_blochWave]
  congr 1
  ext i
  have hfin := Function.HasFiniteSupport.fun_comp_of_injective (siteEquiv C).symm.injective
    (T.hasFiniteSupport_matrixElement_mul (Site.ref i) (R.blochWave k u))
  rw [hamiltonian_apply, ← finsum_comp_equiv (siteEquiv C).symm, finsum_curry _ hfin,
    finsum_eq_sum_of_fintype, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blochHamiltonian_apply, finsum_mul]
  exact finsum_congr fun a => (mul_assoc _ _ _).symm

/-- A Bloch wave solves the Schrödinger equation with energy `ε` exactly when its amplitudes in the
reference cell solve the eigenvalue equation of the Bloch Hamiltonian with eigenvalue `ε`. -/
lemma hamiltonian_blochWave_eq_smul_iff {k : E} {u : C.UnitCell → ℂ} {ε : ℂ} :
    T.hamiltonian (R.blochWave k u) = ε • R.blochWave k u ↔
      T.blochHamiltonian R k *ᵥ u = ε • u := by
  rw [hamiltonian_blochWave, ← map_smul, (R.blochWave_injective k).eq_iff]

end

/-! ## E. Spinless time reversal -/

/-- For a real-space tight-binding Hamiltonian with real matrix elements, reversing the wave
vector complex conjugates each entry of the Bloch Hamiltonian. -/
lemma blochHamiltonian_neg_apply_of_conj_matrixElement_eq
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y) (k : E) (i j : C.UnitCell) :
    T.blochHamiltonian R (-k) i j = conj (T.blochHamiltonian R k i j) := by
  rw [blochHamiltonian_apply, blochHamiltonian_apply]
  symm
  refine (AddEquivClass.map_finsum (starRingAut (R := ℂ)) _).trans ?_
  refine finsum_congr fun a => ?_
  simp [R.blochPhase_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, -Circle.coe_inv, h]

/-- For a real-space tight-binding Hamiltonian with real matrix elements, reversing the wave
vector transposes the Bloch Hamiltonian. -/
lemma blochHamiltonian_neg_eq_transpose_of_conj_matrixElement_eq
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y) (k : E) :
    T.blochHamiltonian R (-k) = (T.blochHamiltonian R k)ᵀ := by
  ext i j
  rw [blochHamiltonian_neg_apply_of_conj_matrixElement_eq T R h, Matrix.transpose_apply]
  exact congrArg (fun M : Matrix C.UnitCell C.UnitCell ℂ => M j i)
    (T.isHermitian_blochHamiltonian R k).eq

end Physlib.CondensedMatter.Crystal.TightBindingModel
