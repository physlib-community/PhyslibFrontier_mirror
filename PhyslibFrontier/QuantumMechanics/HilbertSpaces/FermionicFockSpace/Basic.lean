/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
/-!

# The fermionic Fock space

## i. Overview

By the Pauli exclusion principle, each single-particle mode of a system of identical fermions is
either empty or occupied once. A configuration is therefore the finite set `S` of occupied modes,
and a state assigns an amplitude `ψ(S)` to each configuration with `∑_S |ψ(S)|² < ∞`. These states
form the fermionic Fock space, here in the occupation number basis. There may be infinitely many
modes, as for a quantum field, but each configuration contains finitely many particles.

## ii. Key results

- `FermionicFockSpace` : square-summable amplitudes on finite sets of occupied modes.
- `FermionicFockSpace.occupationState` : the state with given occupied modes.
- `FermionicFockSpace.inner_eq_tsum_symmDiff` : inner products after changing the occupation of a
  mode in every configuration.

## iii. Table of contents

- A. States and occupation numbers

## iv. References

* V. Fock, Konfigurationsraum und zweite Quantelung, Z. Phys. 75 (1932), 622–647, cited as a
  whole (the paper which introduced Fock space, according to the introduction of the Wikipedia
  article below). https://doi.org/10.1007/BF01344458 [ref: fock_1932]
* Wikipedia contributors, Fock space, section Product states, indistinguishable particles, and a
  useful basis for Fock space (the occupation number basis, with occupation numbers `0` and `1` for
  fermions).
  <https://en.wikipedia.org/wiki/Fock_space#Product_states,_indistinguishable_particles,_and_a_useful_basis_for_Fock_space>.
  [ref: wikipedia_fock_space]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 1 (which credits the introduction of Fock spaces in quantum physics to Fock),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#S1, and Section 5.3 (antisymmetric Fock spaces),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#S5.SS3. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

open scoped symmDiff ENNReal InnerProductSpace

/-!

## A. States and occupation numbers

-/

/-- The fermionic Fock space in the occupation number basis. A state is a square-summable family of
complex amplitudes, one for each finite set of occupied modes. The modes are labelled by the
elements of the given type. The construction is due to Fock (1932). -/
abbrev FermionicFockSpace (ι : Type*) : Type _ := lp (fun _ : Finset ι => ℂ) 2

namespace FermionicFockSpace

variable {ι : Type*}

/-- The state `|S⟩` in which exactly the modes in `S` are occupied. -/
def occupationState (S : Finset ι) : FermionicFockSpace ι :=
  open scoped Classical in lp.single 2 S 1

open scoped Classical in
lemma occupationState_apply (S T : Finset ι) :
    occupationState S T = if T = S then 1 else 0 := by
  simp [occupationState, Pi.single_apply]

/-- The Fock space is nonzero, since it contains the vacuum, the state with no occupied modes. -/
instance : Nontrivial (FermionicFockSpace ι) :=
  ⟨occupationState ∅, 0, fun h => one_ne_zero (α := ℂ) <| by
    simpa [occupationState_apply] using congrArg (fun ψ : FermionicFockSpace ι => ψ ∅) h⟩

/-- Changing the occupation of one mode permutes the configurations, so an inner product of states
can be summed over the changed configurations. -/
lemma inner_eq_tsum_symmDiff [DecidableEq ι] (i : ι) (ψ φ : FermionicFockSpace ι) :
    ⟪ψ, φ⟫_ℂ = ∑' S, ⟪ψ (S ∆ {i}), φ (S ∆ {i})⟫_ℂ :=
  ((symmDiff_left_involutive ({i} : Finset ι)).toPerm.tsum_eq fun S => ⟪ψ S, φ S⟫_ℂ).symm

end FermionicFockSpace

end QuantumMechanics
