/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.Basic
import Mathlib.Tactic.Ring
/-!

# Broken bonds in the Ising model

## i. Overview

A broken bond joins opposite spins. Its energy exceeds that of an aligned pair by twice
the coupling constant. A domain wall can therefore be detected and assigned an energy
without choosing an orientation for any of its bonds.

## ii. Key results

- `IsingModel.brokenBonds` : bonds joining opposite spins.
- `IsingModel.energy_eq_card_brokenBonds` : energy relative to the aligned configuration.
## iii. Table of contents

- A. Broken bonds and energy

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  Section 2.5 (finite-region Hamiltonian), <https://arxiv.org/pdf/math/9905031#page=8>.
  [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin

variable {V : Type*} [DecidableEq V] (I : IsingModel V) (Λ : Finset V) (σ : V → IsingSpin)

/-! ## A. Broken bonds and energy -/

/-- Bonds touching the region `Λ` whose two spins are opposite in the configuration `σ`. -/
noncomputable def brokenBonds : Finset (Sym2 V) :=
  (I.bonds Λ).filter fun e => ¬ (e.map σ).IsDiag

variable {I Λ σ} in
lemma mem_brokenBonds {e : Sym2 V} :
    e ∈ I.brokenBonds Λ σ ↔ e ∈ I.bonds Λ ∧ ¬ (e.map σ).IsDiag := Finset.mem_filter

variable {I Λ σ} in
lemma mk_mem_brokenBonds {x y : V} :
    s(x, y) ∈ I.brokenBonds Λ σ ↔ s(x, y) ∈ I.bonds Λ ∧ σ x ≠ σ y := by
  rw [mem_brokenBonds, Sym2.map_mk, Sym2.mk_isDiag_iff]

/-- Each broken bond contributes twice the coupling constant above the aligned energy. -/
lemma energy_eq_card_brokenBonds :
    I.energy Λ σ = -I.coupling * (I.bonds Λ).card +
      2 * I.coupling * (I.brokenBonds Λ σ).card := by
  have h (e : Sym2 V) : I.bondEnergy σ e = -I.coupling +
      (if ¬ (e.map σ).IsDiag then 2 * I.coupling else 0) := by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [bondEnergy_mk, Sym2.map_mk, Sym2.mk_isDiag_iff]
      cases σ x <;> cases σ y <;> simp <;> ring
  simp_rw [energy_eq_sum, h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, brokenBonds]
  ring

end Physlib.CondensedMatter.IsingModel
