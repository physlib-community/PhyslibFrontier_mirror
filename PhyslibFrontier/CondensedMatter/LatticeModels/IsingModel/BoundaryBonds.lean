/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.BrokenBonds
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.WithBoundaryCondition
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Ring
/-!

# Boundary bonds in the Ising model

## i. Overview

If every bond crossing the boundary of a set of sites is broken, reversing the spins
in the set removes precisely those broken bonds. The set need not be connected or have
uniform spins. This allows other domain walls inside it in the Peierls argument.

## ii. Key results

- `IsingModel.boundaryBonds` : bonds crossing the boundary of a finite set.
- `IsingModel.boundaryBonds_symmDiff` : boundaries add under symmetric difference.
- `IsingModel.boundaryBonds_injective` : on an infinite connected lattice, the boundary
  determines the set.
- `IsingModel.brokenBonds_ite_neg` : removal of a domain wall by a spin flip.
- `IsingModel.energy_sub_energy_ite_neg` : energy cost of the domain wall.

## iii. Table of contents

- A. Bonds crossing a boundary
- B. Removal of a domain wall

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  Section 2.5 (finite-region Hamiltonian), <https://arxiv.org/pdf/math/9905031#page=8>.
  [ref: georgii_haggstrom_maes_1999]
* R. Peierls, On Ising's model of ferromagnetism, Math. Proc. Camb. Philos. Soc. 32 (1936),
  pp. 477–481, <https://doi.org/10.1017/S0305004100019174> (the Peierls argument, in which
  spins inside a domain wall are flipped). [ref: peierls_1936]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin

variable {V : Type*} [DecidableEq V] (I : IsingModel V) (Λ A : Finset V) (σ : V → IsingSpin)

/-! ## A. Bonds crossing a boundary -/

/-- The bonds with exactly one end in the set of sites `A`. -/
noncomputable def boundaryBonds : Finset (Sym2 V) :=
  I.brokenBonds A fun x => if x ∈ A then up else down

variable {I A} in
lemma mk_mem_boundaryBonds {x y : V} :
    s(x, y) ∈ I.boundaryBonds A ↔ I.graph.Adj x y ∧ ¬ (x ∈ A ↔ y ∈ A) := by
  rw [boundaryBonds, mk_mem_brokenBonds, mk_mem_bonds]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

variable {I Λ A σ}

/-- A domain wall along a boundary means that spins across every crossing bond disagree. -/
lemma boundaryBonds_subset_brokenBonds_iff (hA : A ⊆ Λ) :
    I.boundaryBonds A ⊆ I.brokenBonds Λ σ ↔
      ∀ x ∈ A, ∀ y ∉ A, I.graph.Adj x y → σ x ≠ σ y := by
  constructor
  · intro h x hx y hy hxy
    exact (mk_mem_brokenBonds.mp (h (mk_mem_boundaryBonds.mpr
      ⟨hxy, fun he => hy (he.mp hx)⟩))).2
  · intro h e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hne⟩ := mk_mem_boundaryBonds.mp he
      rw [mk_mem_brokenBonds, mk_mem_bonds]
      by_cases hx : x ∈ A
      · exact ⟨⟨hxy, .inl (hA hx)⟩, h x hx y (by tauto) hxy⟩
      · have hy : y ∈ A := by tauto
        exact ⟨⟨hxy, .inr (hA hy)⟩, (h y hy x hx hxy.symm).symm⟩

/-- With plus boundary spins the broken bonds are exactly the boundary of the down spins. -/
lemma brokenBonds_withBoundaryCondition_up (I : IsingModel V) (σ : Λ → IsingSpin) :
    I.brokenBonds Λ (withBoundaryCondition σ (fun _ => up)) =
      I.boundaryBonds (Λ.filter fun y => withBoundaryCondition σ (fun _ => up) y = down) := by
  let τ := withBoundaryCondition σ (fun _ => up)
  have hd (y : V) : τ y = down → y ∈ Λ := by
    contrapose!
    intro hy
    simp [τ, withBoundaryCondition_apply_of_notMem _ _ hy]
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mk_mem_brokenBonds, mk_mem_bonds, mk_mem_boundaryBonds, Finset.mem_filter,
      Finset.mem_filter]
    have ha := hd a
    have hb := hd b
    dsimp only [τ] at ha hb
    cases ea : withBoundaryCondition σ (fun _ => up) a <;>
      cases eb : withBoundaryCondition σ (fun _ => up) b <;> grind

/-- The boundary of the symmetric difference of two sets of sites is the symmetric difference
of their boundaries. -/
lemma boundaryBonds_symmDiff (B : Finset V) :
    I.boundaryBonds (symmDiff A B) = symmDiff (I.boundaryBonds A) (I.boundaryBonds B) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_symmDiff, mk_mem_boundaryBonds]
    tauto

/-- On an infinite connected lattice only the empty set of sites has no boundary bonds. -/
lemma boundaryBonds_eq_empty_iff [Infinite V] (h : I.graph.Preconnected) :
    I.boundaryBonds A = ∅ ↔ A = ∅ := by
  refine ⟨fun hA => Finset.eq_empty_of_forall_notMem fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset A
    obtain ⟨p⟩ := h x y
    obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart (A : Set V) hx hy
    have hd : s(d.fst, d.snd) ∈ I.boundaryBonds A :=
      mk_mem_boundaryBonds.2 ⟨d.adj, fun he => h₂ (he.1 h₁)⟩
    simp [hA] at hd
  · rintro rfl
    refine Finset.eq_empty_of_forall_notMem fun e => ?_
    induction e using Sym2.ind with
    | _ x y => simp [mk_mem_boundaryBonds]

/-- On an infinite connected lattice a finite set of sites is determined by its boundary
bonds. -/
lemma boundaryBonds_injective [Infinite V] (h : I.graph.Preconnected) :
    Function.Injective I.boundaryBonds := fun A B hAB => by
  have he : I.boundaryBonds (symmDiff A B) = ∅ := by
    rw [boundaryBonds_symmDiff, hAB, symmDiff_self, Finset.bot_eq_empty]
  exact symmDiff_eq_bot.1 ((boundaryBonds_eq_empty_iff h).1 he)

/-! ## B. Removal of a domain wall -/

/-- Reversing the spins inside a boundary of broken bonds removes just those broken bonds. -/
lemma brokenBonds_ite_neg (hA : A ⊆ Λ) (h : I.boundaryBonds A ⊆ I.brokenBonds Λ σ) :
    I.brokenBonds Λ (fun x => if x ∈ A then -σ x else σ x) =
      I.brokenBonds Λ σ \ I.boundaryBonds A := by
  have hop := (boundaryBonds_subset_brokenBonds_iff hA).mp h
  have heq (x y : V) (hx : x ∈ A) (hy : y ∉ A) (hxy : I.graph.Adj x y) : -σ x = σ y := by
    have hn := hop x hx y hy hxy
    revert hn
    cases σ x <;> cases σ y <;> simp
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [Finset.mem_sdiff, mk_mem_brokenBonds, mk_mem_brokenBonds, mk_mem_boundaryBonds,
      mk_mem_bonds]
    by_cases hxy : I.graph.Adj x y
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp [hx, hy]
      · simp [hx, hy, hxy, heq x y hx hy hxy]
      · simp [hx, hy, hxy, heq y x hy hx hxy.symm]
      · simp [hx, hy]
    · simp [hxy]

/-- Removing a domain wall lowers the energy by twice the coupling per crossing bond
in a ferromagnet. -/
lemma energy_sub_energy_ite_neg (hA : A ⊆ Λ) (h : I.boundaryBonds A ⊆ I.brokenBonds Λ σ) :
    I.energy Λ σ - I.energy Λ (fun x => if x ∈ A then -σ x else σ x) =
      2 * I.coupling * (I.boundaryBonds A).card := by
  rw [energy_eq_card_brokenBonds, energy_eq_card_brokenBonds, brokenBonds_ite_neg hA h,
    Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]
  ring

end Physlib.CondensedMatter.IsingModel
