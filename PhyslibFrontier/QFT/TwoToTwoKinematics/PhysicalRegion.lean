/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Basic
/-!

# The physical regions of two-particle scattering

## i. Overview

Crossing symmetry relates the processes `A + B → C + D`, `A + C̄ → B̄ + D` and `A + D̄ → C + B̄`. We
count all four four-momenta as incoming, so an incoming particle has positive energy and an outgoing
one has negative energy. The three processes are then distinguished by which two particles have
positive energy. The kinematics with a given pair of incoming particles form the physical region of
that process.

With the particles labelled `0`, `1`, `2` and `3`, the particle `0` comes in together with the
particle `1`, `2` or `3`. These are the `s`-channel, the `t`-channel and the `u`-channel. They are
named after the Mandelstam variable which is the square of the total energy in the centre-of-mass
frame, divided by the square of the speed of light.

The physical regions are disjoint, because a particle cannot have both signs of the energy. For
positive masses even the values of the Mandelstam variables are different. In the `t`-channel the
variable `t` is at least `((m 0 + m 2) * c)²`, the threshold for two particles of masses `m 0` and
`m 2`. In the `s`-channel it is a momentum transfer, which is at most `((m 0 - m 2) * c)²`. Here `c`
is the speed of light. For positive masses the upper bound on `t` in the `s`-channel lies below
its lower bound in the `t`-channel. Even a complex Lorentz transformation preserves `t`, so it
cannot connect these channels.
The amplitudes of the three processes are functions on separate regions.
Crossing symmetry says that they are nevertheless boundary values of one analytic function. Its
proof needs analytic continuation through complex four-momenta.

## ii. Key results

- `TwoToTwoKinematics.physicalRegion` : the on-shell kinematics with a given incoming pair.
- `TwoToTwoKinematics.swap_smul_mem_physicalRegion_iff` : relabelling the particles maps the
  physical region of one channel to that of another.
- `TwoToTwoKinematics.disjoint_physicalRegion` : the physical regions of two channels are disjoint.
- `TwoToTwoKinematics.sq_add_mul_le_mandelstam_of_mem_physicalRegion` : the threshold for the
  incoming pair.
- `TwoToTwoKinematics.mandelstam_le_sq_sub_mul_of_mem_physicalRegion` : the bound on the momentum
  transfer.
- `TwoToTwoKinematics.mandelstam_lt_mandelstam_of_mem_physicalRegion` : the Mandelstam variables
  separate the physical regions.

## iii. Table of contents

- A. The physical region of a channel
- B. Crossing
- C. Lorentz transformations
- D. Thresholds and momentum transfers
- E. The physical regions are disjoint
- F. The incoming pair

## iv. References

* Mizera, Crossing symmetry in the planar limit, section III, introduction, the physical regions as
  disjoint domains labelled by the signs of the energies.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S3>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section I.B, the physical regions of the three
  channels in the plane of `s` and `t`.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.Vector
open scoped Pointwise

variable {d : ℕ} {K K' : TwoToTwoKinematics (Vector d)} {c : SpeedOfLight} {m : Fin 4 → ℝ}
  {i j k l : Fin 4}

/-!

## A. The physical region of a channel

-/

/-- The physical region of the process in which the particles `i` and `j` come in and the other two
go out. Each particle `k` has the mass `m k`, and `c` is the speed of light. The incoming particles
are on their mass shells. The outgoing ones are on the negative-energy shells, since they are
recorded with minus their four-momentum. The physical regions of the `s`-, `t`- and `u`-channels are
those of the pairs `0, 1`, `0, 2` and `0, 3`. -/
def physicalRegion (c : SpeedOfLight) (m : Fin 4 → ℝ) (i j : Fin 4) :
    Set (TwoToTwoKinematics (Vector d)) :=
  {K | K.momentum i ∈ massShell c (m i) ∧ K.momentum j ∈ massShell c (m j) ∧
    ∀ k, k ≠ i → k ≠ j → K.momentum k ∈ -(massShell c (m k))}

/-- The kinematics are in the physical region of an incoming pair when the pair is on the
positive-energy mass shells and the other two particles are on the negative-energy ones. -/
lemma mem_physicalRegion_iff :
    K ∈ physicalRegion c m i j ↔
      K.momentum i ∈ massShell c (m i) ∧ K.momentum j ∈ massShell c (m j) ∧
        ∀ k, k ≠ i → k ≠ j → K.momentum k ∈ -(massShell c (m k)) := Iff.rfl

/-- The physical region does not depend on the order of the two incoming particles. -/
lemma physicalRegion_comm (c : SpeedOfLight) (m : Fin 4 → ℝ) (i j : Fin 4) :
    (physicalRegion c m i j : Set (TwoToTwoKinematics (Vector d))) = physicalRegion c m j i := by
  ext K
  rw [mem_physicalRegion_iff, mem_physicalRegion_iff]
  exact ⟨fun h => ⟨h.2.1, h.1, fun k hj hi => h.2.2 k hi hj⟩,
    fun h => ⟨h.2.1, h.1, fun k hi hj => h.2.2 k hj hi⟩⟩

/-- The kinematics in a physical region are on shell. -/
lemma isOnShell_of_mem_physicalRegion (hK : K ∈ physicalRegion c m i j) : K.IsOnShell c m := by
  refine isOnShell_iff.mpr fun k => ?_
  by_cases hi : k = i
  · exact hi ▸ minkowskiProduct_self_eq_of_mem_massShell hK.1
  by_cases hj : k = j
  · exact hj ▸ minkowskiProduct_self_eq_of_mem_massShell hK.2.1
  · exact (mem_neg_massShell_iff.mp (hK.2.2 k hi hj)).1

/-- A process with incoming four-momenta `p₁`, `p₂` and outgoing four-momenta `p₃`, `p₄` is in the
physical region of the `s`-channel exactly when all four are on the mass shells of their
particles. -/
lemma ofIncomingOutgoing_mem_physicalRegion_iff {p₁ p₂ p₃ p₄ : Vector d} {h : p₁ + p₂ = p₃ + p₄} :
    ofIncomingOutgoing p₁ p₂ p₃ p₄ h ∈ physicalRegion c m 0 1 ↔
      p₁ ∈ massShell c (m 0) ∧ p₂ ∈ massShell c (m 1) ∧
        p₃ ∈ massShell c (m 2) ∧ p₄ ∈ massShell c (m 3) := by
  simp [mem_physicalRegion_iff, Fin.forall_fin_succ]

/-!

## B. Crossing

-/

/-- Relabelling by the permutation `σ` maps the physical region with incoming particles `i` and `j`
to the one with incoming particles `σ i` and `σ j`. The masses `m` are relabelled as well. -/
lemma perm_smul_mem_physicalRegion_iff (σ : Equiv.Perm (Fin 4)) :
    σ • K ∈ physicalRegion c m (σ i) (σ j) ↔ K ∈ physicalRegion c (m ∘ σ) i j := by
  rw [mem_physicalRegion_iff, mem_physicalRegion_iff, ← σ.forall_congr_right]
  simp only [perm_smul_momentum_apply, Function.comp_apply, ne_eq, σ.apply_eq_iff_eq]

/-- Crossing the particles `j` and `k` maps the physical region with incoming particles `i` and `j`
to the one with incoming particles `i` and `k`. For example, crossing `1` and `2` maps the
`s`-channel to the `t`-channel. -/
lemma swap_smul_mem_physicalRegion_iff (hij : i ≠ j) (hik : i ≠ k) :
    Equiv.swap j k • K ∈ physicalRegion c m i k ↔
      K ∈ physicalRegion c (m ∘ Equiv.swap j k) i j := by
  have h := perm_smul_mem_physicalRegion_iff (K := K) (c := c) (m := m) (i := i) (j := j)
    (Equiv.swap j k)
  rwa [Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left] at h

/-!

## C. Lorentz transformations

-/

/-- Inertial observers whose clocks run forward agree on which particles come in and which go
out. -/
lemma lorentzGroup_smul_mem_physicalRegion_iff {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) :
    Λ • K ∈ physicalRegion c m i j ↔ K ∈ physicalRegion c m i j := by
  simp only [mem_physicalRegion_iff, lorentzGroup_smul_momentum, Set.mem_neg, ← smul_neg,
    lorentzGroup_smul_mem_massShell_iff hΛ]

/-!

## D. Thresholds and momentum transfers

-/

/-- The Mandelstam invariant of the incoming particles `i` and `j`, of masses `m i` and `m j`, is at
least `((m i + m j) * c)²`, where `c` is the speed of light. In the `s`-channel this is the
threshold `((m 0 + m 1) * c)² ≤ s`. -/
lemma sq_add_mul_le_mandelstam_of_mem_physicalRegion (hK : K ∈ physicalRegion c m i j) :
    ((m i + m j) * c.val) ^ 2 ≤ K.mandelstam i j :=
  sq_add_mul_le_minkowskiProduct_add_self_of_mem_massShell hK.1 hK.2.1

/-- The Mandelstam invariant of the outgoing particles `k` and `l`, of masses `m k` and `m l`, is at
least `((m k + m l) * c)²`, where `c` is the speed of light. So a collision can only produce the two
particles if it has enough energy. -/
lemma sq_add_mul_le_mandelstam_of_mem_physicalRegion_of_ne (hK : K ∈ physicalRegion c m i j)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ((m k + m l) * c.val) ^ 2 ≤ K.mandelstam k l := by
  rw [mandelstam_eq_minkowskiProduct, ← minkowskiProduct_neg_neg, neg_add]
  exact sq_add_mul_le_minkowskiProduct_add_self_of_mem_massShell
    (Set.mem_neg.mp (hK.2.2 k hki hkj)) (Set.mem_neg.mp (hK.2.2 l hli hlj))

/-- The Mandelstam invariant of an incoming particle `i` and an outgoing particle `k`, of masses
`m i` and `m k`, is at most `((m i - m k) * c)²`, where `c` is the speed of light. So the momentum
transfer is not timelike when the masses are equal. -/
lemma mandelstam_le_sq_sub_mul_of_mem_physicalRegion (hK : K ∈ physicalRegion c m i j)
    (hki : k ≠ i) (hkj : k ≠ j) : K.mandelstam i k ≤ ((m i - m k) * c.val) ^ 2 := by
  rw [mandelstam_eq_minkowskiProduct, ← sub_neg_eq_add]
  exact minkowskiProduct_sub_self_le_sq_sub_mul_of_mem_massShell hK.1
    (Set.mem_neg.mp (hK.2.2 k hki hkj))

/-!

## E. The physical regions are disjoint

-/

/-- The physical regions of two channels are disjoint. The particle `j` comes in with the particle
`i` in one of them, and goes out in the other. -/
lemma disjoint_physicalRegion (hji : j ≠ i) (hjk : j ≠ k) :
    Disjoint (physicalRegion c m i j : Set (TwoToTwoKinematics (Vector d)))
      (physicalRegion c m i k) :=
  Set.disjoint_left.mpr fun _ hK hK' =>
    (timeComponent_pos_of_mem_massShell hK.2.1).not_gt
      (mem_neg_massShell_iff.mp (hK'.2.2 j hji hjk)).2

/-- For positive masses, the Mandelstam invariant of the particles `i` and `k` is smaller when `k`
goes out than when it comes in with `i`. So the physical regions of two channels do not even share
values of the Mandelstam variables. -/
lemma mandelstam_lt_mandelstam_of_mem_physicalRegion (hi : 0 < m i) (hk : 0 < m k) (hki : k ≠ i)
    (hkj : k ≠ j) (hK : K ∈ physicalRegion c m i j) (hK' : K' ∈ physicalRegion c m i k) :
    K.mandelstam i k < K'.mandelstam i k := by
  have hmass : 0 < m i * m k * c.val ^ 2 := mul_pos (mul_pos hi hk) (pow_pos c.pos 2)
  linarith [mandelstam_le_sq_sub_mul_of_mem_physicalRegion hK hki hkj,
    sq_add_mul_le_mandelstam_of_mem_physicalRegion hK']

open Lorentz.ComplexVector in
/-- Physical configurations in distinct channels with incoming pairs `i, j` and `i, k` have
 disjoint complex Lorentz orbits when particles `i` and `k` both have positive mass. -/
lemma disjoint_complexLorentzGroup_orbit_map_ofReal_of_mem_physicalRegion
    {P Q : TwoToTwoKinematics (Vector 3)} (hi : 0 < m i) (hk : 0 < m k)
    (hki : k ≠ i) (hkj : k ≠ j) (hP : P ∈ physicalRegion c m i j)
    (hQ : Q ∈ physicalRegion c m i k) :
    Disjoint (MulAction.orbit complexLorentzGroup (P.map ofReal))
      (MulAction.orbit complexLorentzGroup (Q.map ofReal)) := by
  refine Set.disjoint_left.mpr fun W hWP hWQ => ?_
  have h := (mandelstam_eq_of_mem_complexLorentzGroup_orbit _ hWP i k).symm.trans
    (mandelstam_eq_of_mem_complexLorentzGroup_orbit _ hWQ i k)
  rw [mandelstam_map_ofReal, mandelstam_map_ofReal, Complex.ofReal_inj] at h
  exact (mandelstam_lt_mandelstam_of_mem_physicalRegion hi hk hki hkj hP hQ).ne h

/-!

## F. The incoming pair

-/

/-- The total four-momentum of the incoming pair in a physical region is in the causal future of
the origin. -/
lemma causallyFollows_zero_momentum_add_of_mem_physicalRegion
    (hK : K ∈ physicalRegion c m i j) : causallyFollows 0 (K.momentum i + K.momentum j) :=
  causallyFollows_zero_add (causallyFollows_zero_of_mem_massShell hK.1)
    (causallyFollows_zero_of_mem_massShell hK.2.1)

/-- The total four-momentum of the incoming pair in a physical region is nonzero. -/
lemma momentum_add_ne_zero_of_mem_physicalRegion (hK : K ∈ physicalRegion c m i j) :
    K.momentum i + K.momentum j ≠ 0 := fun h => by
  have := congrArg timeComponent h
  rw [timeComponent_add] at this
  linarith [timeComponent_pos_of_mem_massShell hK.1, timeComponent_pos_of_mem_massShell hK.2.1,
    show (0 : Vector d).timeComponent = 0 from rfl]

end TwoToTwoKinematics
