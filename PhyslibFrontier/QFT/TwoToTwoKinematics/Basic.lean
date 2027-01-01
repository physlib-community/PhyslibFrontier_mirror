/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.Tensors.HasMinkowskiProduct
public import Mathlib.Algebra.BigOperators.Fin
/-!

# The kinematics of two-particle scattering

## i. Overview

In a two-particle scattering process, two particles collide and two particles come out, as in
`A + B → C + D`. Crossing symmetry relates this process to the processes `A + C̄ → B̄ + D` and
`A + D̄ → C + B̄`. In these, a particle of the final state is exchanged with a particle of the
initial state, and both are replaced by their antiparticles.

To treat the three processes together, we count the four-momenta of all four particles as
incoming. An outgoing particle with four-momentum `p` is recorded with the four-momentum `-p`.
Conservation of four-momentum then says that the four four-momenta sum to zero. In this module we
define such a set of four-momenta, the kinematics of the process. The particles are labelled
`0`, `1`, `2` and `3`.

The four-momenta lie in a momentum space `V`. For real four-momenta it is the space of Lorentz
vectors, in any number of space dimensions. Analytic continuation of the amplitudes needs complex
four-momenta, and then `V` is the space of complex Lorentz vectors.

In this convention the three processes differ only in which two particles have positive energy.
Crossing is therefore a relabelling of the particles, so the permutations of the four labels act on
the kinematics. The Lorentz group also acts on real kinematics, by transforming all four
four-momenta. An additive map between momentum spaces, such as the inclusion of real four-momenta
into complex ones, carries kinematics to kinematics.

Physlib's Minkowski product is mostly minus, as in the reference of Mizera below.

## ii. Key results

- `TwoToTwoKinematics` : four four-momenta, counted as incoming, which sum to zero.
- `TwoToTwoKinematics.momentum_zero_add_momentum_one` : the total four-momentum of the particles
  `0` and `1` is minus that of the particles `2` and `3`.
- `TwoToTwoKinematics.ofIncomingOutgoing` : the kinematics of two incoming and two outgoing
  four-momenta with the same total.
- `TwoToTwoKinematics.perm_smul_momentum_apply` : relabelling the particles by a permutation.
- `TwoToTwoKinematics.lorentzGroup_smul_momentum` : a Lorentz transformation acts on each of the
  four four-momenta.
- `TwoToTwoKinematics.map` : the kinematics carried to another momentum space.
- `TwoToTwoKinematics.mem_range_map_iff` : the kinematics carried by an injective map are those
  with all four four-momenta in its range.
- `TwoToTwoKinematics.totalMomentum` : the total four-momentum of the particles `0` and `1`.

## iii. Table of contents

- A. The kinematics of two-particle scattering
- B. Conservation of four-momentum
- C. Incoming and outgoing four-momenta
- D. Relabelling the particles
- E. Lorentz transformations
- F. Maps between momentum spaces
- G. The total momentum of the incoming pair

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  three processes related by crossing.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]
* Mizera, Crossing symmetry in the planar limit, section I.B, the conventions with all
  four-momenta incoming and the mostly minus metric.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section IV.A.1, a path through complex
  four-momenta which sum to zero. It exchanges the signs of the energies of two particles.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]

-/

@[expose] public section

open Lorentz

/-!

## A. The kinematics of two-particle scattering

-/

/-- The four-momenta, in the momentum space `V`, of the four particles in a two-particle scattering
process. All four are counted as incoming, so an outgoing particle with four-momentum `p` is
recorded with the four-momentum `-p`. The particles are labelled `0`, `1`, `2` and `3`. -/
@[ext]
structure TwoToTwoKinematics (V : Type*) [AddCommGroup V] where
  /-- The four-momentum of each of the four particles, counted as incoming. -/
  momentum : Fin 4 → V
  /-- The four incoming four-momenta sum to zero, by conservation of four-momentum. -/
  sum_momentum : ∑ i, momentum i = 0

namespace TwoToTwoKinematics

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] (K : TwoToTwoKinematics V)

/-!

## B. Conservation of four-momentum

-/

/-- By conservation of four-momentum, the total four-momentum of the particles `0` and `1` is
minus that of the particles `2` and `3`. -/
lemma momentum_zero_add_momentum_one :
    K.momentum 0 + K.momentum 1 = -(K.momentum 2 + K.momentum 3) :=
  eq_neg_of_add_eq_zero_left (by rw [← K.sum_momentum, Fin.sum_univ_four]; abel)

/-- By conservation of four-momentum, the total four-momentum of the particles `0` and `2` is
minus that of the particles `1` and `3`. -/
lemma momentum_zero_add_momentum_two :
    K.momentum 0 + K.momentum 2 = -(K.momentum 1 + K.momentum 3) :=
  eq_neg_of_add_eq_zero_left (by rw [← K.sum_momentum, Fin.sum_univ_four]; abel)

/-- By conservation of four-momentum, the total four-momentum of the particles `0` and `3` is
minus that of the particles `1` and `2`. -/
lemma momentum_zero_add_momentum_three :
    K.momentum 0 + K.momentum 3 = -(K.momentum 1 + K.momentum 2) :=
  eq_neg_of_add_eq_zero_left (by rw [← K.sum_momentum, Fin.sum_univ_four]; abel)

/-!

## C. Incoming and outgoing four-momenta

-/

/-- The kinematics of a process with incoming four-momenta `p₁`, `p₂` and outgoing four-momenta
`p₃`, `p₄`, which have the same total. The particles `0` and `1` carry `p₁` and `p₂`. The
particles `2` and `3` carry `-p₃` and `-p₄`, since all four-momenta are counted as incoming. -/
def ofIncomingOutgoing (p₁ p₂ p₃ p₄ : V) (h : p₁ + p₂ = p₃ + p₄) :
    TwoToTwoKinematics V where
  momentum := ![p₁, p₂, -p₃, -p₄]
  sum_momentum := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    rw [add_assoc, h]
    abel

variable {p₁ p₂ p₃ p₄ : V} {h : p₁ + p₂ = p₃ + p₄}

@[simp]
lemma ofIncomingOutgoing_momentum_zero : (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).momentum 0 = p₁ := rfl

@[simp]
lemma ofIncomingOutgoing_momentum_one : (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).momentum 1 = p₂ := rfl

@[simp]
lemma ofIncomingOutgoing_momentum_two : (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).momentum 2 = -p₃ := rfl

@[simp]
lemma ofIncomingOutgoing_momentum_three :
    (ofIncomingOutgoing p₁ p₂ p₃ p₄ h).momentum 3 = -p₄ := rfl

/-!

## D. Relabelling the particles

-/

/-- The permutations of the four labels act on the kinematics by relabelling the particles. The
particle with label `i` gets the label `σ i` under the permutation `σ`. -/
instance : MulAction (Equiv.Perm (Fin 4)) (TwoToTwoKinematics V) where
  smul σ K := ⟨fun i => K.momentum (σ⁻¹ i), (Equiv.sum_comp σ⁻¹ K.momentum).trans K.sum_momentum⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- After relabelling by the permutation `σ`, the particle with label `i` has the four-momentum
that the particle with label `σ⁻¹ i` had before. -/
lemma perm_smul_momentum (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (σ • K).momentum i = K.momentum (σ⁻¹ i) := rfl

/-- Relabelling by the permutation `σ` gives the four-momentum of the particle `i` to the
particle `σ i`. -/
@[simp]
lemma perm_smul_momentum_apply (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (σ • K).momentum (σ i) = K.momentum i := by
  rw [perm_smul_momentum, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-!

## E. Lorentz transformations

-/

/-- The Lorentz group acts on the kinematics by transforming each of the four four-momenta. A
change of inertial frame keeps the total four-momentum zero. -/
noncomputable instance {d : ℕ} : MulAction (LorentzGroup d) (TwoToTwoKinematics (Vector d)) where
  smul Λ K := ⟨fun i => Λ • K.momentum i,
    (map_sum (Vector.actionCLM Λ) K.momentum Finset.univ).symm.trans
      (by rw [K.sum_momentum, map_zero])⟩
  one_smul K := TwoToTwoKinematics.ext (funext fun i => one_smul _ (K.momentum i))
  mul_smul Λ Λ' K := TwoToTwoKinematics.ext (funext fun i => mul_smul Λ Λ' (K.momentum i))

/-- The Lorentz transformation `Λ` of the kinematics transforms the four-momentum of each particle
by `Λ`. -/
@[simp]
lemma lorentzGroup_smul_momentum {d : ℕ} (K : TwoToTwoKinematics (Vector d)) (Λ : LorentzGroup d)
    (i : Fin 4) : (Λ • K).momentum i = Λ • K.momentum i := rfl

/-!

## F. Maps between momentum spaces

-/

variable {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]

/-- The kinematics with each four-momentum carried to the momentum space `W` by the additive map
`f`, which keeps the total four-momentum zero. An example is the inclusion of real four-momenta into
complex ones. -/
def map (f : F) (K : TwoToTwoKinematics V) : TwoToTwoKinematics W where
  momentum i := f (K.momentum i)
  sum_momentum := by rw [← map_sum, K.sum_momentum, map_zero]

/-- After carrying the kinematics by the map `f`, the particle `i` has the four-momentum
`f (K.momentum i)`. -/
@[simp]
lemma map_momentum (f : F) (i : Fin 4) : (K.map f).momentum i = f (K.momentum i) := rfl

/-- Two kinematics are equal if an injective map `f` of momentum spaces carries them to the same
kinematics, for example if real kinematics are equal as complex ones. -/
lemma map_injective {f : F} (hf : Function.Injective f) :
    Function.Injective (map f : TwoToTwoKinematics V → TwoToTwoKinematics W) := fun _ _ h =>
  TwoToTwoKinematics.ext (funext fun i => hf (congrFun (congrArg momentum h) i))

/-- The kinematics carried by an injective map `f` of momentum spaces are those in which all four
four-momenta lie in the range of `f`. -/
lemma mem_range_map_iff {f : F} (hf : Function.Injective f) {K' : TwoToTwoKinematics W} :
    K' ∈ Set.range (map f : TwoToTwoKinematics V → TwoToTwoKinematics W) ↔
      ∀ i, K'.momentum i ∈ Set.range f := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨K, rfl⟩ i
    exact ⟨K.momentum i, rfl⟩
  · choose p hp using h
    refine ⟨⟨p, hf ?_⟩, TwoToTwoKinematics.ext (funext hp)⟩
    rw [map_sum, map_zero, ← K'.sum_momentum]
    exact Finset.sum_congr rfl fun i _ => hp i

/-- Relabelling the particles by the permutation `σ` and then carrying the four-momenta by the map
`f` gives the same result as doing so in the other order. -/
lemma map_perm_smul (f : F) (σ : Equiv.Perm (Fin 4)) : (σ • K).map f = σ • K.map f := rfl

/-!

## G. The total momentum of the incoming pair

-/

/-- The total four-momentum of the particles `0` and `1`. -/
def totalMomentum (K : TwoToTwoKinematics V) : V := K.momentum 0 + K.momentum 1

lemma totalMomentum_eq_momentum_zero_add_momentum_one :
    K.totalMomentum = K.momentum 0 + K.momentum 1 := rfl

/-- By conservation of four-momentum, the four-momentum of particle `3` is minus the sum of the
total four-momentum of the particles `0` and `1` and the four-momentum of particle `2`. -/
lemma momentum_three_eq_neg_totalMomentum_add :
    K.momentum 3 = -(K.totalMomentum + K.momentum 2) := by
  rw [totalMomentum_eq_momentum_zero_add_momentum_one, momentum_zero_add_momentum_one]
  abel

end TwoToTwoKinematics
