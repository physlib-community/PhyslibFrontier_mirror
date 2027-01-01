/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.SingleSite
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.ThermodynamicLimit
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.SquareLattice.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.LocalObservables
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Topology.Algebra.Module.Basic
/-!

# The states of the Ising model with a constant boundary condition

## i. Overview

The thermodynamic limit lets a finite region grow until it covers the whole lattice. In a
ferromagnet the expectation value of a local observable has a limit when all boundary spins point
the same way. These limits form a state of the infinite lattice. It is the plus state when the
boundary spins point up, and the minus state when they point down. The lattice may be any locally
finite graph.

Each state is linear in the observable, positive, and equal to one on the constant observable one.
The spin flip exchanges the two states, so their magnetisations are opposite. A symmetry of the
lattice, such as a translation of the square lattice, leaves each state unchanged.

For an increasing observable, the expectation value in the plus state is at most every
finite-volume one with all boundary spins up. The expectation value in the minus state is at least
every finite-volume one with all boundary spins down. When the two states agree, the boundary
condition has no influence in the thermodynamic limit. When they differ, it is felt arbitrarily
far away, which is the mark of two coexisting phases.

Both states satisfy the Dobrushin–Lanford–Ruelle (DLR) equations. Averaging first over a finite
region, with the other spins fixed, does not change the state. The two states agree exactly when
the magnetisation of the plus state vanishes at every site.

At high temperature they do agree. Let every site have at most `Δ` neighbours. If
`Δ tanh (β J) < 1`, there is no spontaneous magnetisation. Here `β` is the inverse temperature and
`J` the coupling constant. On the square lattice the condition is `tanh (β J) < 1/4`.
This does not reach the critical point of the square lattice, where `tanh (β J) = √2 - 1`.
Physlib sets `β = 0` at zero temperature. These lemmas therefore also cover that value. There they
say nothing about the physics of a cold magnet.

## ii. Key results

- `IsingModel.constantBoundaryState` : the state of the infinite lattice obtained from a constant
  boundary condition, the plus or the minus state.
- `IsingModel.tendsto_expectationValue_constantBoundaryState` : the finite-volume expectation values
  converge to it.
- `IsingModel.constantBoundaryState_neg` : the spin flip exchanges the plus and minus states.
- `IsingModel.constantBoundaryState_comp_iso` : the states are invariant under the symmetries of the
  lattice.
- `IsingModel.constantBoundaryState_up_spinObservable_nonneg` : the magnetisation of the plus state
  is non-negative.
- `IsingModel.tendsto_expectationValue_of_constantBoundaryState_eq` : if the plus and minus states
  agree, every choice of boundary condition for each region gives the same limit.
- `IsingModel.constantBoundaryState_expectationValue` : the plus and minus states satisfy the DLR
  equations.
- `IsingModel.constantBoundaryState_down_eq_up_iff` : the two states agree exactly when the
  plus state has no magnetisation.
- `IsingModel.constantBoundaryState_down_eq_up_of_mul_tanh_lt_one` : the two states agree at high
  temperature.

## iii. Table of contents

- A. The thermodynamic limit
- B. Positivity and normalisation
- C. Symmetries
- D. Comparison of the two states
- E. The DLR equations
- F. When the two states agree
- G. The square lattice

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Proposition 4.14](https://arxiv.org/html/math/9905031#S4.Thmthm14) (existence and invariance of
  the plus and minus states) and [Theorem 4.15](https://arxiv.org/html/math/9905031#S4.Thmthm15)
  (the plus and minus states and uniqueness). [ref: georgii_haggstrom_maes_1999]
* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases, Section 2.6,
  Definition 2.1 with [equation (3)](https://arxiv.org/html/math/9905031#S2.E3) (the DLR
  condition). [ref: georgii_haggstrom_maes_1999]
* H. Duminil-Copin and V. Tassion, A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model, [Theorem 2.1](https://arxiv.org/html/1502.03050#S2.Thmtheorem1)
  with equation (2.1) (a condition with `tanh (β J)` under which there is no spontaneous
  magnetisation). For the region made of a single site, the condition becomes
  `Δ tanh (β J) < 1`, the condition used here. [ref: duminil_copin_tassion_2016]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open Filter Topology IsingSpin Crystal

variable {V : Type} [DecidableEq V] {I : IsingModel V} (hJ : 0 ≤ I.coupling)
  (kB : BoltzmannConstant) (T : Temperature) (s : IsingSpin) (f g : localObservables V)

/-! ## A. The thermodynamic limit -/

/-- The state of the infinite ferromagnetic lattice obtained from the constant boundary condition
with every spin equal to `s`, as the thermodynamic limit of the finite-volume expectation values of
local observables. It is the plus state for `s = up` and the minus state for `s = down`. -/
noncomputable def constantBoundaryState : localObservables V →ₗ[ℝ] ℝ :=
  linearMapOfTendsto
    (fun f => limUnder atTop fun Λ : Finset V => I.expectationValue Λ (fun _ => s) kB T f.1)
    (fun Λ : Finset V =>
      (I.expectationValue Λ (fun _ => s) kB T).comp (localObservables V).val.toLinearMap)
    (tendsto_pi_nhds.2 fun f => tendsto_nhds_limUnder
      (exists_tendsto_expectationValue kB T hJ s f))

/-- The finite-volume expectation values of a local observable converge to its expectation value in
the plus or minus state as the region grows to the whole lattice. -/
lemma tendsto_expectationValue_constantBoundaryState :
    Tendsto (fun Λ : Finset V => I.expectationValue Λ (fun _ => s) kB T f.1) atTop
      (𝓝 (constantBoundaryState hJ kB T s f)) :=
  tendsto_nhds_limUnder (exists_tendsto_expectationValue kB T hJ s f)

/-! ## B. Positivity and normalisation -/

/-- The expectation value of the constant observable one in the plus or minus state is one. -/
@[simp] lemma constantBoundaryState_one : constantBoundaryState hJ kB T s 1 = 1 :=
  tendsto_nhds_unique (tendsto_expectationValue_constantBoundaryState hJ kB T s 1)
    (tendsto_const_nhds.congr fun Λ => (I.expectationValue_const Λ _ kB T 1).symm)

variable {f g} in
/-- A local observable that is larger in every configuration has a larger expectation value in the
plus or minus state. -/
lemma constantBoundaryState_mono (h : f.1 ≤ g.1) :
    constantBoundaryState hJ kB T s f ≤ constantBoundaryState hJ kB T s g :=
  le_of_tendsto_of_tendsto' (tendsto_expectationValue_constantBoundaryState hJ kB T s f)
    (tendsto_expectationValue_constantBoundaryState hJ kB T s g)
    fun Λ => I.expectationValue_mono Λ _ kB T h

/-! ## C. Symmetries -/

/-- The expectation value of an observable in the state with boundary spins `-s` is that of the
observable evaluated on flipped spins in the state with boundary spins `s`. -/
lemma constantBoundaryState_neg : constantBoundaryState hJ kB T (-s) f =
    constantBoundaryState hJ kB T s ⟨_, comp_neg_mem_localObservables f.2⟩ :=
  tendsto_nhds_unique (tendsto_expectationValue_constantBoundaryState hJ kB T (-s) f)
    ((tendsto_expectationValue_constantBoundaryState hJ kB T s _).congr
      fun Λ => (I.expectationValue_neg Λ (fun _ => s) kB T f.1).symm)

/-- Flipping the boundary spins reverses the magnetisation at the site `x` in the plus or
minus state. -/
lemma constantBoundaryState_neg_spinObservable (x : V) :
    constantBoundaryState hJ kB T (-s) (spinObservable x) =
      -constantBoundaryState hJ kB T s (spinObservable x) := by
  rw [constantBoundaryState_neg, ← map_neg]
  exact congrArg _ (Subtype.ext (funext fun σ => toReal_neg (σ x)))

/-- The plus and minus states are invariant under every symmetry `φ` of the lattice, applied to
the spins of the observable. -/
lemma constantBoundaryState_comp_iso (φ : I.graph ≃g I.graph) :
    constantBoundaryState hJ kB T s ⟨_, comp_comp_mem_localObservables φ f.2⟩ =
      constantBoundaryState hJ kB T s f := by
  refine tendsto_nhds_unique (tendsto_expectationValue_constantBoundaryState hJ kB T s _) ?_
  have h : Tendsto (fun Λ : Finset V => Λ.image φ.symm) atTop atTop :=
    tendsto_finset_image_atTop_atTop (i := φ) φ.symm_apply_apply
  refine ((tendsto_expectationValue_constantBoundaryState hJ kB T s f).comp h).congr fun Λ => ?_
  exact expectationValue_image Λ (fun _ => s) kB T φ.symm f.1

/-! ## D. Comparison of the two states -/

variable {f} in
/-- The expectation value of an increasing observable in the plus state is at most its
finite-volume expectation value with all boundary spins up, in any region `Λ`. -/
lemma constantBoundaryState_up_le_expectationValue (hf : Monotone f.1) (Λ : Finset V) :
    constantBoundaryState hJ kB T up f ≤ I.expectationValue Λ (fun _ => up) kB T f.1 :=
  (antitone_expectationValue_up kB T hJ hf).le_of_tendsto
    (tendsto_expectationValue_constantBoundaryState hJ kB T up f) Λ

variable {f} in
/-- The expectation value of an increasing observable in the minus state is at least its
finite-volume expectation value with all boundary spins down, in any region `Λ`. -/
lemma expectationValue_le_constantBoundaryState_down (hf : Monotone f.1) (Λ : Finset V) :
    I.expectationValue Λ (fun _ => down) kB T f.1 ≤ constantBoundaryState hJ kB T down f :=
  (monotone_expectationValue_down kB T hJ hf).ge_of_tendsto
    (tendsto_expectationValue_constantBoundaryState hJ kB T down f) Λ

variable {f} in
/-- An increasing observable has a smaller expectation value in the minus state than in the plus
state. -/
lemma constantBoundaryState_down_le_up (hf : Monotone f.1) :
    constantBoundaryState hJ kB T down f ≤ constantBoundaryState hJ kB T up f :=
  le_of_tendsto_of_tendsto' (tendsto_expectationValue_constantBoundaryState hJ kB T down f)
    (tendsto_expectationValue_constantBoundaryState hJ kB T up f) fun Λ =>
      expectationValue_mono_boundaryCondition Λ kB T hJ (fun _ => down_le up) hf

/-- The magnetisation of the plus state is non-negative at every site `x`. -/
lemma constantBoundaryState_up_spinObservable_nonneg (x : V) :
    0 ≤ constantBoundaryState hJ kB T up (spinObservable x) := by
  have h := constantBoundaryState_down_le_up hJ kB T (f := spinObservable x)
    fun _ _ h => toReal_monotone (h x)
  rw [← neg_up, constantBoundaryState_neg_spinObservable] at h
  linarith

/-- The magnetisation of the plus or minus state is at most one at every site `x`. -/
lemma constantBoundaryState_spinObservable_le_one (x : V) :
    constantBoundaryState hJ kB T s (spinObservable x) ≤ 1 :=
  (constantBoundaryState_mono hJ kB T s (f := spinObservable x) (g := 1)
    fun σ => (le_abs_self _).trans (abs_toReal (σ x)).le).trans_eq
    (constantBoundaryState_one hJ kB T s)

/-- If the plus and minus states of a ferromagnet agree, the boundary condition has no influence in
the thermodynamic limit. Every choice of a boundary condition `τ Λ` for each region `Λ` gives
expectation values converging to the plus state. -/
lemma tendsto_expectationValue_of_constantBoundaryState_eq
    (h : constantBoundaryState hJ kB T down = constantBoundaryState hJ kB T up)
    (τ : Finset V → V → IsingSpin) :
    Tendsto (fun Λ => I.expectationValue Λ (τ Λ) kB T f.1) atTop
      (𝓝 (constantBoundaryState hJ kB T up f)) := by
  have hinc (g : localObservables V) (hg : Monotone g.1) :
      Tendsto (fun Λ => I.expectationValue Λ (τ Λ) kB T g.1) atTop
        (𝓝 (constantBoundaryState hJ kB T up g)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h ▸ tendsto_expectationValue_constantBoundaryState hJ kB T down g)
      (tendsto_expectationValue_constantBoundaryState hJ kB T up g)
      (fun Λ => expectationValue_mono_boundaryCondition Λ kB T hJ (fun x => down_le (τ Λ x)) hg)
      (fun Λ => expectationValue_mono_boundaryCondition Λ kB T hJ (fun x => le_up (τ Λ x)) hg)
  obtain ⟨g, k, hg, hk, rfl⟩ := exists_monotone_sub_monotone f
  simpa only [AddSubgroupClass.coe_sub, map_sub] using (hinc g hg).sub (hinc k hk)

/-! ## E. The DLR equations -/

/-- The plus and minus states satisfy the Dobrushin–Lanford–Ruelle (DLR) equations. Averaging a
local observable first over the spins of a finite region `Λ`, with the other spins fixed, does not
change its expectation value in the state. -/
lemma constantBoundaryState_expectationValue (Λ : Finset V) :
    constantBoundaryState hJ kB T s ⟨_, expectationValue_mem_localObservables I Λ kB T f.2⟩ =
      constantBoundaryState hJ kB T s f := by
  refine tendsto_nhds_unique (tendsto_expectationValue_constantBoundaryState hJ kB T s _)
    ((tendsto_expectationValue_constantBoundaryState hJ kB T s f).congr' ?_)
  filter_upwards [eventually_ge_atTop Λ] with Λ' h
  exact (expectationValue_expectationValue_of_subset I _ kB T h f.1).symm

/-- In the plus state, the magnetisation at the site `x` is at most `tanh (β J)` times the sum of
the magnetisations at its neighbours. Here `β` is the inverse temperature and `J` the coupling
constant. -/
lemma constantBoundaryState_up_spinObservable_le_tanh_mul_sum (x : V) :
    constantBoundaryState hJ kB T up (spinObservable x) ≤ Real.tanh (T.β kB * I.coupling) *
      ∑ y ∈ I.graph.neighborFinset x, constantBoundaryState hJ kB T up (spinObservable y) := by
  set t := Real.tanh (T.β kB * I.coupling)
  set g : localObservables V := t • ∑ y ∈ I.graph.neighborFinset x, spinObservable y -
    ⟨_, expectationValue_mem_localObservables I {x} kB T (spinObservable x).2⟩ with hg
  have hmono : Monotone g.1 := fun η η' h => by
    have : I.expectationValue {x} η' kB T (spinObservable x).1 -
        I.expectationValue {x} η kB T (spinObservable x).1 ≤
          t * ∑ y ∈ I.graph.neighborFinset x, ((η' y).toReal - (η y).toReal) :=
      expectationValue_singleton_toReal_sub_le kB T hJ h x
    rw [Finset.sum_sub_distrib, mul_sub] at this
    simp only [hg, AddSubgroupClass.coe_sub, Subalgebra.coe_smul, AddSubmonoidClass.coe_finsetSum,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, spinObservable_apply, smul_eq_mul]
    linarith
  have h := constantBoundaryState_down_le_up hJ kB T hmono
  simp only [hg, map_sub, map_smul, map_sum, constantBoundaryState_expectationValue, ← neg_up,
    constantBoundaryState_neg_spinObservable, Finset.sum_neg_distrib, smul_eq_mul, mul_neg] at h
  linarith

/-! ## F. When the two states agree -/

/-- The plus and minus states agree exactly when the magnetisation of the plus state vanishes at
every site. -/
lemma constantBoundaryState_down_eq_up_iff :
    constantBoundaryState hJ kB T down = constantBoundaryState hJ kB T up ↔
      ∀ x, constantBoundaryState hJ kB T up (spinObservable x) = 0 := by
  have hflip (x : V) : constantBoundaryState hJ kB T down (spinObservable x) =
      -constantBoundaryState hJ kB T up (spinObservable x) :=
    constantBoundaryState_neg_spinObservable hJ kB T up x
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · have := hflip x
    rw [h] at this
    linarith
  have hle (f : localObservables V) :
      constantBoundaryState hJ kB T up f ≤ constantBoundaryState hJ kB T down f := by
    obtain ⟨S, C, -, hf⟩ := exists_monotone_add_smul_sum_spinObservable (-f)
    have := constantBoundaryState_down_le_up hJ kB T hf
    simpa only [map_add, map_smul, map_sum, map_neg, hflip, h, neg_zero, Finset.sum_const_zero,
      smul_zero, add_zero, neg_le_neg_iff] using this
  refine LinearMap.ext fun f => le_antisymm ?_ (hle f)
  simpa only [map_neg, neg_le_neg_iff] using hle (-f)

/-- When every site has at most `Δ` neighbours and `Δ tanh (β J) < 1`, the plus and minus states
agree. Here `β` is the inverse temperature and `J` the coupling constant. -/
lemma constantBoundaryState_down_eq_up_of_mul_tanh_lt_one {Δ : ℕ}
    (hΔ : ∀ x, I.graph.degree x ≤ Δ) (h : Δ * Real.tanh (T.β kB * I.coupling) < 1) :
    constantBoundaryState hJ kB T down = constantBoundaryState hJ kB T up := by
  refine (constantBoundaryState_down_eq_up_iff hJ kB T).2 fun x => ?_
  have : Nonempty V := ⟨x⟩
  set m := fun y => constantBoundaryState hJ kB T up (spinObservable y)
  set t := Real.tanh (T.β kB * I.coupling)
  have ht : 0 ≤ t := Real.tanh_nonneg_iff.2 (mul_nonneg (T.β kB).coe_nonneg hJ)
  have hm₀ (y : V) : 0 ≤ m y := constantBoundaryState_up_spinObservable_nonneg hJ kB T y
  have hbdd : BddAbove (Set.range m) :=
    ⟨1, Set.forall_mem_range.2 (constantBoundaryState_spinObservable_le_one hJ kB T up)⟩
  set M := ⨆ y, m y
  have hM₀ : 0 ≤ M := (hm₀ x).trans (le_ciSup hbdd x)
  have hM : M ≤ Δ * t * M := ciSup_le fun y => by
    refine (constantBoundaryState_up_spinObservable_le_tanh_mul_sum hJ kB T y).trans ?_
    rw [mul_comm (Δ : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht
    refine (Finset.sum_le_card_nsmul _ _ M fun z _ => le_ciSup hbdd z).trans ?_
    rw [nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    exact mul_le_mul_of_nonneg_right (mod_cast hΔ y) hM₀
  have hM' : M ≤ 0 := by
    by_contra hpos
    exact absurd hM (not_le.2 (mul_lt_of_lt_one_left (not_le.1 hpos) h))
  exact le_antisymm ((le_ciSup hbdd x).trans hM') (hm₀ x)

/-! ## G. The square lattice -/

/-- On the ferromagnetic square lattice, the plus and minus states are invariant under the
translation by every integer vector `a`. -/
lemma squareLattice_constantBoundaryState_vadd {J : ℝ} (hJ : 0 ≤ J) (a : Fin 2 → ℤ)
    (f : localObservables (bravais 2).Site) :
    constantBoundaryState (I := squareLattice J) hJ kB T s
        ⟨_, comp_comp_mem_localObservables (a +ᵥ ·) f.2⟩ =
      constantBoundaryState (I := squareLattice J) hJ kB T s f :=
  constantBoundaryState_comp_iso (I := squareLattice J) hJ kB T s f (squareLatticeTranslation J a)

/-- On the ferromagnetic square lattice, the magnetisation of the plus or minus state is the same
at every site `x` as at the origin. -/
lemma squareLattice_constantBoundaryState_spinObservable {J : ℝ} (hJ : 0 ≤ J)
    (x : (bravais 2).Site) :
    constantBoundaryState (I := squareLattice J) hJ kB T s (spinObservable x) =
      constantBoundaryState (I := squareLattice J) hJ kB T s
        (spinObservable (Site.ref default)) := by
  have hx : x.cell +ᵥ (Site.ref default : (bravais 2).Site) = x :=
    bravais_site_ext_iff.2 (add_zero _)
  refine Eq.trans ?_ (squareLattice_constantBoundaryState_vadd kB T s hJ x.cell _)
  exact congrArg _ (Subtype.ext (funext fun σ => congrArg (fun y => (σ y).toReal) hx.symm))

/-- On the ferromagnetic square lattice, the plus and minus states agree exactly when the plus
state has no magnetisation at the origin. -/
lemma squareLattice_constantBoundaryState_down_eq_up_iff {J : ℝ} (hJ : 0 ≤ J) :
    constantBoundaryState (I := squareLattice J) hJ kB T down =
        constantBoundaryState (I := squareLattice J) hJ kB T up ↔
      constantBoundaryState (I := squareLattice J) hJ kB T up
        (spinObservable (Site.ref default)) = 0 := by
  refine (constantBoundaryState_down_eq_up_iff (I := squareLattice J) hJ kB T).trans ?_
  exact ⟨fun h => h _, fun h x =>
    (squareLattice_constantBoundaryState_spinObservable kB T up hJ x).trans h⟩

/-- On the ferromagnetic square lattice the plus and minus states agree when `tanh (β J) < 1/4`.
Here `β` is the inverse temperature and `J` the coupling constant. -/
lemma squareLattice_constantBoundaryState_down_eq_up_of_tanh_lt {J : ℝ} (hJ : 0 ≤ J)
    (h : Real.tanh (T.β kB * J) < 1 / 4) :
    constantBoundaryState (I := squareLattice J) hJ kB T down =
      constantBoundaryState (I := squareLattice J) hJ kB T up :=
  constantBoundaryState_down_eq_up_of_mul_tanh_lt_one (I := squareLattice J) hJ kB T (Δ := 4)
    (fun x => (squareLattice_degree J x).le)
    (by rw [squareLattice_coupling, Nat.cast_ofNat]; linarith)

end IsingModel

end Physlib.CondensedMatter
