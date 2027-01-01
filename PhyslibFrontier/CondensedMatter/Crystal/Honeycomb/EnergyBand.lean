/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.StructureFactor
public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.TightBindingModel
public import PhyslibFrontier.CondensedMatter.Crystal.TightBindingModel.EnergyBand
/-!

# Energy bands of a honeycomb crystal

## i. Overview

Time reversal exchanges the two valleys of graphene. For real hopping the dispersion around
one valley determines the dispersion around the other. This relation does not require the two
bands to touch at either valley.

For nearest-neighbour hopping the bands are symmetric about the mean sublattice energy.
The minimum splitting is the absolute difference of the sublattice energies.
Both valley centres attain this minimum for the planar honeycomb lattice.
For nonzero hopping these are the only minima up to reciprocal lattice translations.
Each band of every honeycomb model attains its highest and its lowest energy.

## ii. Key results

- `Crystal.TightBindingModel.energyBand_honeycombDiracPoint_K_add` : opposite displacements
  from the two valley centres give the same energies for real hopping amplitudes.

- `Crystal.TightBindingModel.exists_norm_eq_energyBand_honeycombDiracPoint_add_eq` : a displacement
  from either valley centre has the energies of a displacement of the same length from `K`.
- `Crystal.TightBindingModel.energyBand_honeycombTightBindingModel_zero` : the upper band from the
  sublattice energies and the hopping contribution.
- `Crystal.TightBindingModel.isLeast_energyBand_honeycombTightBindingModel_sub` :
  the minimum direct gap.

## iii. Table of contents

- A. The two valleys
- B. Band splitting from hopping and sublattice asymmetry
- C. Ordered bands and graphene
- D. Valley energies and band edges
- E. Planar dispersion and all band contacts
- F. Band extrema

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eqs. (3), (5) and (6) (nearest-neighbour limit),
  <https://arxiv.org/pdf/0709.1163#page=4>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.TightBindingModel

open scoped ComplexConjugate

variable (T : TightBindingModel Crystal.honeycomb) {a : ℝ}

/-! ## A. The two valleys -/

/-- For a real-space tight-binding Hamiltonian with real matrix elements on the honeycomb crystal
with carbon-carbon distance `a`, opposite wave vector shifts from the two valley centres give
equal energies in each band. -/
lemma energyBand_honeycombDiracPoint_K_add (ha : a ≠ 0)
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y)
    (q : EuclideanSpace ℝ (Fin 2)) :
    T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K + q) =
      T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K' - q) := by
  rw [← T.energyBand_neg_of_conj_matrixElement_eq (Embedding.honeycomb a) h, neg_add,
    sub_eq_add_neg]
  apply T.energyBand_eq_of_blochPhase_eq
  rw [Embedding.blochPhase_add, Embedding.blochPhase_add,
    Embedding.blochPhase_neg_honeycombDiracPoint_K ha]

/-- For a real-space tight-binding Hamiltonian with real matrix elements on the honeycomb crystal
with carbon-carbon distance `a`, the two valley centres have the same energy in each band. -/
lemma energyBand_honeycombDiracPoint_K_eq_K' (ha : a ≠ 0)
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y) :
    T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K) =
      T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K') := by
  simpa using T.energyBand_honeycombDiracPoint_K_add ha h 0

/-- For a real-space tight-binding Hamiltonian with real matrix elements on the honeycomb crystal
with carbon-carbon distance `a`, the energies at a displacement from either valley centre are the
energies at a displacement of the same length from the valley centre `K`. -/
lemma exists_norm_eq_energyBand_honeycombDiracPoint_add_eq (ha : a ≠ 0)
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y)
    (v : HoneycombValley) (q : EuclideanSpace ℝ (Fin 2)) :
    ∃ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = ‖q‖ ∧
      T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a v + q) =
        T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K + p) := by
  cases v
  · exact ⟨q, rfl, rfl⟩
  · exact ⟨-q, norm_neg q, by rw [T.energyBand_honeycombDiracPoint_K_add ha h, sub_neg_eq_add]⟩

/-! ## B. Band splitting from hopping and sublattice asymmetry -/

open HoneycombSublattice

variable (V : honeycomb.UnitCell → ℝ) (t : ℝ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Embedding honeycomb E) (k : E)

/-- The sum of the two nearest-neighbour honeycomb band energies is independent of hopping. -/
lemma energyBand_honeycombTightBindingModel_add :
    (honeycombTightBindingModel V t).energyBand R k 0 +
      (honeycombTightBindingModel V t).energyBand R k 1 = V A + V B := by
  have h := (honeycombTightBindingModel V t).sum_energyBand_eq_trace R k
  rw [trace_blochHamiltonian_honeycombTightBindingModel] at h
  exact_mod_cast (Fin.sum_univ_two (fun i =>
    ((honeycombTightBindingModel V t).energyBand R k i : ℂ))).symm.trans h

/-- Intersublattice coupling lowers the product of the nearest-neighbour honeycomb band
energies by its squared magnitude. -/
lemma energyBand_honeycombTightBindingModel_mul :
    (honeycombTightBindingModel V t).energyBand R k 0 *
      (honeycombTightBindingModel V t).energyBand R k 1 =
      V A * V B - ‖(honeycombTightBindingModel V t).blochHamiltonian R k A B‖ ^ 2 := by
  have h := (honeycombTightBindingModel V t).prod_energyBand_eq_det R k
  rw [det_blochHamiltonian_honeycombTightBindingModel] at h
  exact_mod_cast (Fin.prod_univ_two (fun i =>
    ((honeycombTightBindingModel V t).energyBand R k i : ℂ))).symm.trans h

/-- The sublattice energy difference and twice the magnitude of the hopping contribution
combine in quadrature to give the nearest-neighbour honeycomb band splitting. -/
lemma energyBand_honeycombTightBindingModel_sub :
    (honeycombTightBindingModel V t).energyBand R k 0 -
      (honeycombTightBindingModel V t).energyBand R k 1 =
      √((V A - V B) ^ 2 + 4 *
        ‖(honeycombTightBindingModel V t).blochHamiltonian R k A B‖ ^ 2) := by
  have h := (honeycombTightBindingModel V t).energyBand_antitone R k
    (show (0 : Fin (Fintype.card honeycomb.UnitCell)) ≤ 1 by decide)
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (sub_nonneg.mpr h)).mpr
  have hs := energyBand_honeycombTightBindingModel_add V t R k
  have hp := energyBand_honeycombTightBindingModel_mul V t R k
  linear_combination -congrArg (fun x : ℝ => x ^ 2) hs + 4 * hp

/-- The sublattice energy difference bounds the nearest-neighbour honeycomb band
splitting from below in magnitude. -/
lemma abs_sub_le_energyBand_honeycombTightBindingModel_sub :
    |V A - V B| ≤ (honeycombTightBindingModel V t).energyBand R k 0 -
      (honeycombTightBindingModel V t).energyBand R k 1 := by
  rw [energyBand_honeycombTightBindingModel_sub, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- The nearest-neighbour honeycomb bands touch exactly for equal sublattice energies
and vanishing intersublattice coupling. -/
lemma energyBand_honeycombTightBindingModel_eq_iff :
    (honeycombTightBindingModel V t).energyBand R k 0 =
      (honeycombTightBindingModel V t).energyBand R k 1 ↔
      V A = V B ∧ (honeycombTightBindingModel V t).blochHamiltonian R k A B = 0 := by
  rw [← sub_eq_zero, energyBand_honeycombTightBindingModel_sub,
    Real.sqrt_eq_zero (by positivity), add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [sub_eq_zero]

/-! ## C. Ordered bands and graphene -/

/-- The upper nearest-neighbour honeycomb band lies half the band splitting above
the mean sublattice energy. -/
lemma energyBand_honeycombTightBindingModel_zero :
    (honeycombTightBindingModel V t).energyBand R k 0 =
      (V A + V B + √((V A - V B) ^ 2 +
        4 * ‖(honeycombTightBindingModel V t).blochHamiltonian R k A B‖ ^ 2)) / 2 := by
  rw [← energyBand_honeycombTightBindingModel_sub,
    ← energyBand_honeycombTightBindingModel_add V t R k]
  ring

/-- The lower nearest-neighbour honeycomb band lies half the band splitting below
the mean sublattice energy. -/
lemma energyBand_honeycombTightBindingModel_one :
    (honeycombTightBindingModel V t).energyBand R k 1 =
      (V A + V B - √((V A - V B) ^ 2 +
        4 * ‖(honeycombTightBindingModel V t).blochHamiltonian R k A B‖ ^ 2)) / 2 := by
  rw [← energyBand_honeycombTightBindingModel_sub,
    ← energyBand_honeycombTightBindingModel_add V t R k]
  ring

/-- The upper band of nearest-neighbour graphene is the hopping magnitude times the
magnitude of the sum of the three neighbouring cell phases. -/
lemma energyBand_honeycombTightBindingModel_zero_zero :
    (honeycombTightBindingModel 0 t).energyBand R k 0 =
      |t| * ‖1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1]‖ := by
  rw [energyBand_honeycombTightBindingModel_zero,
    blochHamiltonian_honeycombTightBindingModel_A_B]
  rw [show (0 : honeycomb.UnitCell → ℝ) A = 0 by rfl,
    show (0 : honeycomb.UnitCell → ℝ) B = 0 by rfl]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h : √(4 : ℝ) = 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [h, Real.sqrt_sq (by positivity)]
  ring

/-- The lower band of nearest-neighbour graphene is the negative of the upper band. -/
lemma energyBand_honeycombTightBindingModel_zero_one :
    (honeycombTightBindingModel 0 t).energyBand R k 1 =
      -(|t| * ‖1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1]‖) := by
  rw [← energyBand_honeycombTightBindingModel_zero_zero]
  have h := energyBand_honeycombTightBindingModel_add 0 t R k
  rw [show (0 : honeycomb.UnitCell → ℝ) A = 0 by rfl,
    show (0 : honeycomb.UnitCell → ℝ) B = 0 by rfl, add_zero] at h
  linarith

/-! ## D. Valley energies and band edges -/

variable (v : HoneycombValley)

/-- At either valley centre the nearest-neighbour honeycomb band splitting is the absolute
sublattice energy difference for carbon-carbon distance `a`. -/
lemma energyBand_honeycombTightBindingModel_sub_honeycombDiracPoint (ha : a ≠ 0) :
    (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v) 0 -
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v) 1 = |V A - V B| := by
  have h := (honeycombTightBindingModel V t).energyBand_honeycombDiracPoint_K_eq_K' ha
    (conj_matrixElement_honeycombTightBindingModel V t)
  cases v <;> simp only [← h, energyBand_honeycombTightBindingModel_sub,
    blochHamiltonian_honeycombTightBindingModel_A_B,
    Embedding.one_add_blochPhase_honeycombDiracPoint_K_add_eq_zero ha, mul_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs]

/-- At either valley centre the two bands of nearest-neighbour graphene with carbon-carbon
distance `a` touch at zero energy. -/
lemma energyBand_honeycombTightBindingModel_zero_honeycombDiracPoint (ha : a ≠ 0) :
    (honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a)
      (Embedding.honeycombDiracPoint a v) = 0 := by
  have hs := energyBand_honeycombTightBindingModel_add 0 t (Embedding.honeycomb a)
    (Embedding.honeycombDiracPoint a v)
  have hd := energyBand_honeycombTightBindingModel_sub_honeycombDiracPoint 0 t v ha
  rw [show (0 : honeycomb.UnitCell → ℝ) A = 0 by rfl,
    show (0 : honeycomb.UnitCell → ℝ) B = 0 by rfl] at hs hd
  simp only [sub_self, abs_zero, add_zero] at hs hd
  funext i
  have hi : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  rcases hi with rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith

/-- The minimum direct gap of the planar nearest-neighbour honeycomb model with
carbon-carbon distance `a` is the absolute sublattice energy difference. -/
lemma isLeast_energyBand_honeycombTightBindingModel_sub (ha : a ≠ 0) :
    IsLeast (Set.range fun q =>
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) q 0 -
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) q 1) |V A - V B| := by
  refine ⟨⟨_, energyBand_honeycombTightBindingModel_sub_honeycombDiracPoint V t .K ha⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact abs_sub_le_energyBand_honeycombTightBindingModel_sub V t _ q

/-- The upper nearest-neighbour honeycomb band never falls below the larger sublattice
energy. -/
lemma max_le_energyBand_honeycombTightBindingModel_zero :
    max (V A) (V B) ≤ (honeycombTightBindingModel V t).energyBand R k 0 := by
  have h := abs_le.mp (abs_sub_le_energyBand_honeycombTightBindingModel_sub V t R k)
  have hs := energyBand_honeycombTightBindingModel_add V t R k
  exact max_le (by linarith) (by linarith)

/-- The lower nearest-neighbour honeycomb band never exceeds the smaller sublattice
energy. -/
lemma energyBand_honeycombTightBindingModel_one_le_min :
    (honeycombTightBindingModel V t).energyBand R k 1 ≤ min (V A) (V B) := by
  have h := abs_le.mp (abs_sub_le_energyBand_honeycombTightBindingModel_sub V t R k)
  have hs := energyBand_honeycombTightBindingModel_add V t R k
  exact le_min (by linarith) (by linarith)

/-- At either valley centre the upper nearest-neighbour honeycomb band reaches the larger
sublattice energy for carbon-carbon distance `a`. -/
lemma energyBand_honeycombTightBindingModel_zero_honeycombDiracPoint_eq_max (ha : a ≠ 0) :
    (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
      (Embedding.honeycombDiracPoint a v) 0 = max (V A) (V B) := by
  have hs := energyBand_honeycombTightBindingModel_add V t (Embedding.honeycomb a)
    (Embedding.honeycombDiracPoint a v)
  have hd := energyBand_honeycombTightBindingModel_sub_honeycombDiracPoint V t v ha
  rcases le_total (V A) (V B) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    rw [max_eq_right h]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    rw [max_eq_left h]
    linarith

/-- At either valley centre the lower nearest-neighbour honeycomb band reaches the smaller
sublattice energy for carbon-carbon distance `a`. -/
lemma energyBand_honeycombTightBindingModel_one_honeycombDiracPoint_eq_min (ha : a ≠ 0) :
    (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
      (Embedding.honeycombDiracPoint a v) 1 = min (V A) (V B) := by
  have hs := energyBand_honeycombTightBindingModel_add V t (Embedding.honeycomb a)
    (Embedding.honeycombDiracPoint a v)
  rw [energyBand_honeycombTightBindingModel_zero_honeycombDiracPoint_eq_max V t v ha] at hs
  linarith [max_add_min (V A) (V B)]

/-- No pair of wave vectors gives a smaller separation between the upper and lower
nearest-neighbour honeycomb bands than the direct gap at a valley centre for
carbon-carbon distance `a`. -/
lemma energyBand_honeycombTightBindingModel_sub_honeycombDiracPoint_le (ha : a ≠ 0)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v) 0 -
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v) 1 ≤
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) p 0 -
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) q 1 := by
  rw [energyBand_honeycombTightBindingModel_zero_honeycombDiracPoint_eq_max V t v ha,
    energyBand_honeycombTightBindingModel_one_honeycombDiracPoint_eq_min V t v ha]
  exact sub_le_sub (max_le_energyBand_honeycombTightBindingModel_zero V t _ p)
    (energyBand_honeycombTightBindingModel_one_le_min V t _ q)

/-! ## E. Planar dispersion and all band contacts -/

variable (p : EuclideanSpace ℝ (Fin 2))

/-- The upper nearest-neighbour graphene band is the nonnegative square-root branch of the
cosine dispersion. -/
lemma energyBand_honeycombTightBindingModel_zero_zero_eq_sqrt (a : ℝ) :
    (honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a) p 0 =
      |t| * √(3 + 2 * Real.cos (√3 * a * p 1) +
        4 * Real.cos (√3 * a * p 1 / 2) * Real.cos (3 * a * p 0 / 2)) := by
  rw [energyBand_honeycombTightBindingModel_zero_zero,
    ← Embedding.norm_honeycombStructureFactor_honeycomb_sq, Real.sqrt_sq (norm_nonneg _),
    Embedding.honeycombStructureFactor_eq]

/-- The lower nearest-neighbour graphene band is the nonpositive square-root branch of the
cosine dispersion. -/
lemma energyBand_honeycombTightBindingModel_zero_one_eq_neg_sqrt (a : ℝ) :
    (honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a) p 1 =
      -(|t| * √(3 + 2 * Real.cos (√3 * a * p 1) +
        4 * Real.cos (√3 * a * p 1 / 2) * Real.cos (3 * a * p 0 / 2))) := by
  rw [energyBand_honeycombTightBindingModel_zero_one,
    ← energyBand_honeycombTightBindingModel_zero_zero,
    energyBand_honeycombTightBindingModel_zero_zero_eq_sqrt]

/-- For nonzero nearest-neighbour hopping the planar honeycomb band splitting reaches the
absolute sublattice energy difference only at the two valleys modulo reciprocal translations. -/
lemma energyBand_honeycombTightBindingModel_sub_eq_abs_iff (ha : a ≠ 0) (ht : t ≠ 0) :
    (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) p 0 -
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) p 1 = |V A - V B| ↔
      ∃ v, p - Embedding.honeycombDiracPoint a v ∈ (Embedding.honeycomb a).reciprocalLattice := by
  rw [energyBand_honeycombTightBindingModel_sub,
    Real.sqrt_eq_iff_eq_sq (by positivity) (abs_nonneg _), sq_abs,
    blochHamiltonian_honeycombTightBindingModel_A_B, ← Embedding.honeycombStructureFactor_eq,
    ← Embedding.honeycombStructureFactor_honeycomb_eq_zero_iff p ha]
  simp [ht]

/-- For nonzero nearest-neighbour hopping the planar honeycomb bands touch precisely at
reciprocal translates of the Dirac points when the sublattice energies are equal. -/
lemma energyBand_honeycombTightBindingModel_eq_iff_exists_honeycombDiracPoint
    (ha : a ≠ 0) (ht : t ≠ 0) :
    (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) p 0 =
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a) p 1 ↔
      V A = V B ∧ ∃ v, p - Embedding.honeycombDiracPoint a v ∈
        (Embedding.honeycomb a).reciprocalLattice := by
  rw [energyBand_honeycombTightBindingModel_eq_iff,
    blochHamiltonian_honeycombTightBindingModel_A_B, ← Embedding.honeycombStructureFactor_eq,
    ← Embedding.honeycombStructureFactor_honeycomb_eq_zero_iff p ha]
  simp [ht]

/-! ## F. Band extrema -/

/-- Each band of a tight-binding model on the honeycomb crystal with carbon-carbon distance `a`
attains its highest energy over all wave vectors. -/
lemma exists_forall_energyBand_honeycomb_le (ha : a ≠ 0)
    (i : Fin (Fintype.card Crystal.honeycomb.UnitCell)) :
    ∃ k₀ : EuclideanSpace ℝ (Fin 2), ∀ k,
      T.energyBand (Embedding.honeycomb a) k i ≤ T.energyBand (Embedding.honeycomb a) k₀ i :=
  T.exists_forall_energyBand_le _ (Embedding.isReciprocalBasis_honeycomb ha)
    (Embedding.isSpaceFilling_honeycomb ha) i

/-- Each band of a tight-binding model on the honeycomb crystal with carbon-carbon distance `a`
attains its lowest energy over all wave vectors. -/
lemma exists_forall_le_energyBand_honeycomb (ha : a ≠ 0)
    (i : Fin (Fintype.card Crystal.honeycomb.UnitCell)) :
    ∃ k₀ : EuclideanSpace ℝ (Fin 2), ∀ k,
      T.energyBand (Embedding.honeycomb a) k₀ i ≤ T.energyBand (Embedding.honeycomb a) k i :=
  T.exists_forall_le_energyBand _ (Embedding.isReciprocalBasis_honeycomb ha)
    (Embedding.isSpaceFilling_honeycomb ha) i

end Physlib.CondensedMatter.Crystal.TightBindingModel
