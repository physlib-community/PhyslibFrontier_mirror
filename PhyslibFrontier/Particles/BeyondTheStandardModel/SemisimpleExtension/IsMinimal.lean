/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Hom.IsEquivalence
/-!

# Minimal semisimple extensions of the Standard Model gauge algebra

## i. Overview

Allanach, Gripaios and Tooby-Smith catalogue the anomaly-free semisimple gauge algebras that
contain the Standard Model gauge algebra and act on given fermions. The smallest of these, the
minimal extensions, are the smallest steps of unification beyond the Standard Model. In their
catalogue for three generations, Table I, `su(5)` acting on three copies of `5̄ ⊕ 10 ⊕ 1` is one
of them.

An anomaly-free extension is minimal when every morphism into it is an equivalence. So no
semisimple gauge algebra between the Standard Model gauge algebra and it is strictly smaller.
Equivalently, every extension that it contains also contains it.

Any extension with a morphism into an anomaly-free one is anomaly free too, by
`SemisimpleExtension.Hom.isAnomalyFree`. So, unlike for maximal extensions, the extensions that a
minimal extension is compared with need not be assumed anomaly free. Semisimplicity matters here.
The Standard Model gauge algebra itself is not semisimple, by
`StandardModel.GaugeAlgebra.not_isSemisimple`, so it is never an extension. If it were, it would
be the only minimal extension, since every extension contains it.

Lean sorts types into size levels. The gauge algebras that a minimal extension is compared with are
taken at the same level as its own. This is no restriction in practice: every extension is
finite-dimensional, so its gauge algebra can be taken to be a subalgebra of `su(n)`.

## ii. Key results

- `SemisimpleExtension.IsMinimal` : an anomaly-free extension with no strictly smaller
  extension.
- `SemisimpleExtension.isMinimal_iff_forall_hom` : an anomaly-free extension is minimal exactly
  when every extension it contains also contains it.
- `SemisimpleExtension.Hom.IsEquivalence.isMinimal_iff` : minimality depends only on the
  equivalence class of the extension.
- `SemisimpleExtension.isMinimal_of_isCoatom_range_embedding` : an anomaly-free extension is
  minimal when the Standard Model gauge algebra is a maximal subalgebra of it.

## iii. Table of contents

- A. Minimal extensions
- B. Minimality of equivalent extensions
- C. Extensions with the Standard Model as a maximal subalgebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section II, where minimal extensions are defined,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, whose last five rows are the minimal extensions for three generations,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel

universe u

namespace SemisimpleExtension

variable {n : ℕ} {γ : FermionRepresentation GaugeAlgebra n}
  {G : Type u} [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G]
  {G' : Type u} [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G']
  {E : SemisimpleExtension γ G} {E' : SemisimpleExtension γ G'}

/-!

## A. Minimal extensions

-/

/-- A semisimple extension is minimal when it is anomaly free and every morphism into it, from
  another extension, is an equivalence. No semisimple gauge algebra containing the Standard Model
  gauge algebra is strictly smaller. -/
def IsMinimal (E : SemisimpleExtension γ G) : Prop :=
  E.fermionRepresentation.IsAnomalyFree ∧
    ∀ (G'' : Type u) [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
      (E'' : SemisimpleExtension γ G''), ∀ f : Hom E'' E, f.IsEquivalence

/-- A semisimple extension is minimal exactly when it is anomaly free and every morphism into it
  is an equivalence. -/
lemma isMinimal_iff (E : SemisimpleExtension γ G) :
    E.IsMinimal ↔ E.fermionRepresentation.IsAnomalyFree ∧
      ∀ (G'' : Type u) [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
        (E'' : SemisimpleExtension γ G''), ∀ f : Hom E'' E, f.IsEquivalence :=
  Iff.rfl

/-- A minimal extension is anomaly free. -/
lemma IsMinimal.isAnomalyFree (hE : E.IsMinimal) : E.fermionRepresentation.IsAnomalyFree :=
  ((isMinimal_iff E).mp hE).1

/-- Every morphism into a minimal extension is an equivalence. -/
lemma IsMinimal.isEquivalence (hE : E.IsMinimal) (f : Hom E' E) : f.IsEquivalence :=
  ((isMinimal_iff E).mp hE).2 G' E' f

/-- An extension that contains a strictly smaller extension is not minimal. -/
lemma not_isMinimal_of_hom (f : Hom E' E) (hf : ¬ f.IsEquivalence) : ¬ E.IsMinimal :=
  fun hE => hf (hE.isEquivalence f)

/-- An anomaly-free extension is minimal exactly when every extension contained in it also
  contains it. -/
lemma isMinimal_iff_forall_hom (E : SemisimpleExtension γ G) :
    E.IsMinimal ↔ E.fermionRepresentation.IsAnomalyFree ∧
      ∀ (G'' : Type u) [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
        (E'' : SemisimpleExtension γ G''), Hom E'' E → Nonempty (Hom E E'') := by
  refine ⟨fun hE => ⟨hE.isAnomalyFree, fun G'' _ _ _ E'' f => ⟨f.symm (hE.isEquivalence f)⟩⟩,
    fun hE => (isMinimal_iff E).mpr ⟨hE.1, fun G'' _ _ _ E'' f => ?_⟩⟩
  obtain ⟨g⟩ := hE.2 G'' E'' f
  exact Hom.isEquivalence_of_hom f g

/-!

## B. Minimality of equivalent extensions

Equivalent extensions describe the same physics, so minimality depends only on the equivalence
class. In the catalogue each minimal extension is listed once, up to equivalence.

-/

/-- Of two equivalent semisimple extensions, one is minimal exactly when the other is. -/
lemma Hom.IsEquivalence.isMinimal_iff {f : Hom E' E} (hf : f.IsEquivalence) :
    E'.IsMinimal ↔ E.IsMinimal := by
  rw [SemisimpleExtension.isMinimal_iff, SemisimpleExtension.isMinimal_iff,
    hf.isAnomalyFree_iff]
  refine and_congr_right fun _ => ⟨fun h G'' _ _ _ E'' g => ?_, fun h G'' _ _ _ E'' g => ?_⟩
  · have hfg := h G'' E'' ((f.symm hf).comp g)
    rw [Hom.isEquivalence_iff, Hom.comp_toLieHom, LieHom.coe_comp] at hfg
    exact hfg.of_comp_left (f.symm hf).injective
  · have hfg := h G'' E'' (f.comp g)
    rw [Hom.isEquivalence_iff, Hom.comp_toLieHom, LieHom.coe_comp] at hfg
    exact hfg.of_comp_left f.injective

/-- An extension contained in a minimal extension is minimal too: it is equivalent to the
  minimal one. -/
lemma IsMinimal.of_hom (hE : E.IsMinimal) (f : Hom E' E) : E'.IsMinimal :=
  ((hE.isEquivalence f).isMinimal_iff).mpr hE

/-!

## C. Extensions with the Standard Model as a maximal subalgebra

An extension contained in another one contains the Standard Model gauge algebra, and is strictly
larger than it. When the Standard Model gauge algebra is a maximal subalgebra, nothing else fits in
between.

-/

/-- An anomaly-free semisimple extension is minimal when the Standard Model gauge algebra is a
  maximal subalgebra of its gauge algebra. -/
lemma isMinimal_of_isCoatom_range_embedding (hE : E.fermionRepresentation.IsAnomalyFree)
    (hmax : IsCoatom E.embedding.range) : E.IsMinimal := by
  refine (isMinimal_iff E).mpr ⟨hE, fun G'' _ _ _ E'' f => ?_⟩
  have hle : E.embedding.range ≤ f.toLieHom.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨E''.embedding a, f.toLieHom_embedding a⟩
  rcases hle.eq_or_lt with heq | hlt
  · refine absurd (fun x => ?_) E''.embedding_not_surjective
    obtain ⟨a, ha⟩ : f.toLieHom x ∈ E.embedding.range := heq ▸ f.toLieHom.mem_range_self x
    exact ⟨a, f.injective ((f.toLieHom_embedding a).trans ha)⟩
  · exact f.isEquivalence_iff.mpr ((LieHom.range_eq_top _).mp (hmax.2 _ hlt))

end SemisimpleExtension
