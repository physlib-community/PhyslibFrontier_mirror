/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Order.Hom.Lattice
/-!

# Order isomorphisms of products of linear orders

## i. Overview

An order isomorphism between products of two nontrivial linear orders acts independently
on the factors, possibly interchanging them. The key observation is that a lattice homomorphism
from a product to a linear order depends on at most one coordinate.

## ii. Key results

- `OrderIso.exists_eq_prodCongr_or_eq_prodComm_trans` : every order isomorphism between
  products of two nontrivial linear orders is a product of order isomorphisms up to a swap.

## iii. Table of contents

- A. Coordinates of a product isomorphism
- B. Decomposition into order isomorphisms

## iv. References

-/

@[expose] public section

namespace OrderIso

variable {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-!

## A. Coordinates of a product isomorphism

-/

variable {ε : Type*} [LinearOrder ε]

private lemma eq_on_rows_or_eq_on_columns (e : α × β ≃o γ × δ)
    (π : LatticeHom (γ × δ) ε) (a b : α) (x y : β) :
    (π (e (a, x)) = π (e (a, y)) ∧ π (e (b, y)) = π (e (b, x))) ∨
    (π (e (a, x)) = π (e (b, x)) ∧ π (e (b, y)) = π (e (a, y))) := by
  have hi : π (e (a, x)) ⊓ π (e (b, y)) = π (e (a, y)) ⊓ π (e (b, x)) := by
    rw [← InfHomClass.map_inf π, ← InfHomClass.map_inf π, ← e.map_inf, ← e.map_inf,
      Prod.mk_inf_mk, Prod.mk_inf_mk, inf_comm x]
  have hs : π (e (a, x)) ⊔ π (e (b, y)) = π (e (a, y)) ⊔ π (e (b, x)) := by
    rw [← SupHomClass.map_sup π, ← SupHomClass.map_sup π, ← e.map_sup, ← e.map_sup,
      Prod.mk_sup_mk, Prod.mk_sup_mk, sup_comm x]
  rcases le_total (π (e (a, x))) (π (e (b, y))) with u | u <;>
    rcases le_total (π (e (a, y))) (π (e (b, x))) with v | v <;>
    simp only [inf_eq_left.mpr, inf_eq_right.mpr, sup_eq_left.mpr, sup_eq_right.mpr, u, v] at hi hs
  all_goals grind

private lemma depends_on_one (e : α × β ≃o γ × δ)
    (π : LatticeHom (γ × δ) ε) :
    (∀ a x y, π (e (a, x)) = π (e (a, y))) ∨ (∀ x a b, π (e (a, x)) = π (e (b, x))) := by
  by_cases hc : ∀ x a b, π (e (a, x)) = π (e (b, x))
  · exact Or.inr hc
  push Not at hc
  obtain ⟨x, a, b, hab⟩ := hc
  left
  have he (c : α) (y : β) : π (e (c, x)) = π (e (c, y)) := by
    rcases eq_on_rows_or_eq_on_columns e π c a x y with u | u
    · exact u.1
    rcases eq_on_rows_or_eq_on_columns e π c b x y with v | v
    · exact v.1
    exact (hab (u.1.symm.trans v.1)).elim
  exact fun c y z => (he c y).symm.trans (he c z)

/-!

## B. Decomposition into order isomorphisms

-/

variable [Nontrivial α] [Nontrivial β]

private lemma exists_eq_prodCongr (e : α × β ≃o γ × δ)
    (h : ∀ a x y, (e (a, x)).1 = (e (a, y)).1)
    (k : ∀ x a b, (e (a, x)).2 = (e (b, x)).2) :
    ∃ (f : α ≃o γ) (g : β ≃o δ), e = f.prodCongr g := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  obtain ⟨x⟩ := (inferInstance : Nonempty β)
  let f : α ↪o γ := OrderEmbedding.ofMapLEIff (fun b => (e (b, x)).1) (by
    intro b c
    simpa only [Prod.le_def, k x b c, le_refl, and_true] using e.le_iff_le (x := (b, x))
      (y := (c, x)))
  let g : β ↪o δ := OrderEmbedding.ofMapLEIff (fun y => (e (a, y)).2) (by
    intro y z
    simpa only [Prod.le_def, h a y z, le_refl, true_and] using e.le_iff_le (x := (a, y))
      (y := (a, z)))
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨⟨b, y⟩, ht⟩ := e.surjective (t, (e (a, x)).2)
    exact ⟨b, (h b x y).trans (congrArg Prod.fst ht)⟩
  have hg : Function.Surjective g := by
    intro t
    obtain ⟨⟨b, y⟩, ht⟩ := e.surjective ((e (a, x)).1, t)
    exact ⟨y, (k y a b).trans (congrArg Prod.snd ht)⟩
  refine ⟨ofSurjective f hf, ofSurjective g hg, ?_⟩
  ext ⟨b, y⟩
  · exact h b y x
  · exact k y b a

lemma exists_eq_prodCongr_or_eq_prodComm_trans (e : α × β ≃o γ × δ) :
    (∃ (f : α ≃o γ) (g : β ≃o δ), e = f.prodCongr g) ∨
    (∃ (f : β ≃o γ) (g : α ≃o δ), e = prodComm.trans (f.prodCongr g)) := by
  rcases depends_on_one e LatticeHom.fst with h | h <;>
    rcases depends_on_one e LatticeHom.snd with k | k
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne β
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    exact (hxy (congrArg Prod.snd (e.injective (Prod.ext (h a x y) (k a x y))))).elim
  · exact Or.inl (exists_eq_prodCongr e h k)
  · obtain ⟨f, g, he⟩ := exists_eq_prodCongr (prodComm.trans e) h k
    exact Or.inr ⟨f, g, by rw [← he]; rfl⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne α
    obtain ⟨x⟩ := (inferInstance : Nonempty β)
    exact (hab (congrArg Prod.fst (e.injective (Prod.ext (h x a b) (k x a b))))).elim

end OrderIso
