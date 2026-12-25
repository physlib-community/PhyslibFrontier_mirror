/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Hom.IsEquivalence
/-!

# Maximal semisimple extensions of the Standard Model gauge algebra

## i. Overview

Allanach, Gripaios and Tooby-Smith catalogue the anomaly-free semisimple gauge algebras that
contain the Standard Model gauge algebra and act on given fermions. Many of these algebras sit
inside others. The largest ones, the maximal extensions, are listed first in their catalogue for
three generations, Table I.

An anomaly-free extension is maximal when every morphism out of it, into another anomaly-free
extension, is an equivalence. So no anomaly-free gauge algebra is strictly larger than it.
Equivalently, every anomaly-free extension that contains it is also contained in it.

Anomaly freedom matters here. Without it, `su(n)` acting in its defining way would contain every
extension. By `SemisimpleExtension.fermionRepresentation_not_surjective`, for `n ≥ 3` an
anomaly-free extension is never all of `su(n)`.

Lean sorts types into size levels. The gauge algebras that a maximal extension is compared with are
taken at the same level as its own. This is no restriction in practice: every extension is
finite-dimensional, so its gauge algebra can be taken to be a subalgebra of `su(n)`.

## ii. Key results

- `SemisimpleExtension.IsMaximal` : an anomaly-free extension with no strictly larger anomaly-free
  extension.
- `SemisimpleExtension.isMaximal_iff_forall_hom` : an anomaly-free extension is maximal exactly
  when every anomaly-free extension containing it is contained in it.
- `SemisimpleExtension.Hom.IsEquivalence.isMaximal_iff` : maximality depends only on the
  equivalence class of the extension.

## iii. Table of contents

- A. Maximal extensions
- B. Maximality of equivalent extensions

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section II, where maximal extensions are defined,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, which lists the 24 maximal extensions for three generations,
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

## A. Maximal extensions

-/

/-- A semisimple extension is maximal when it is anomaly free and every morphism out of it, into
  another anomaly-free extension, is an equivalence. No anomaly-free gauge algebra acting on the
  same fermions is strictly larger. -/
def IsMaximal (E : SemisimpleExtension γ G) : Prop :=
  E.fermionRepresentation.IsAnomalyFree ∧
    ∀ (G'' : Type u) [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
      (E'' : SemisimpleExtension γ G''), E''.fermionRepresentation.IsAnomalyFree →
      ∀ f : Hom E E'', f.IsEquivalence

/-- A semisimple extension is maximal exactly when it is anomaly free and every morphism out of
  it, into another anomaly-free extension, is an equivalence. -/
lemma isMaximal_iff (E : SemisimpleExtension γ G) :
    E.IsMaximal ↔ E.fermionRepresentation.IsAnomalyFree ∧
      ∀ (G'' : Type u) [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
        (E'' : SemisimpleExtension γ G''), E''.fermionRepresentation.IsAnomalyFree →
        ∀ f : Hom E E'', f.IsEquivalence :=
  Iff.rfl

/-- A maximal extension is anomaly free. -/
lemma IsMaximal.isAnomalyFree (hE : E.IsMaximal) : E.fermionRepresentation.IsAnomalyFree :=
  ((isMaximal_iff E).mp hE).1

/-- Every morphism out of a maximal extension, into an anomaly-free extension, is an
  equivalence. -/
lemma IsMaximal.isEquivalence (hE : E.IsMaximal) (f : Hom E E')
    (hE' : E'.fermionRepresentation.IsAnomalyFree) : f.IsEquivalence :=
  ((isMaximal_iff E).mp hE).2 G' E' hE' f

/-- An extension contained in a strictly larger anomaly-free extension is not maximal. -/
lemma not_isMaximal_of_hom (f : Hom E E') (hE' : E'.fermionRepresentation.IsAnomalyFree)
    (hf : ¬ f.IsEquivalence) : ¬ E.IsMaximal :=
  fun hE => hf (hE.isEquivalence f hE')

/-- An anomaly-free extension is maximal exactly when every anomaly-free extension containing it
  is also contained in it. -/
lemma isMaximal_iff_forall_hom (E : SemisimpleExtension γ G) :
    E.IsMaximal ↔ E.fermionRepresentation.IsAnomalyFree ∧
      ∀ (G'' : Type u) [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
        (E'' : SemisimpleExtension γ G''), E''.fermionRepresentation.IsAnomalyFree →
        Hom E E'' → Nonempty (Hom E'' E) := by
  refine ⟨fun hE => ⟨hE.isAnomalyFree,
      fun G'' _ _ _ E'' hE'' f => ⟨f.symm (hE.isEquivalence f hE'')⟩⟩,
    fun hE => (isMaximal_iff E).mpr ⟨hE.1, fun G'' _ _ _ E'' hE'' f => ?_⟩⟩
  obtain ⟨g⟩ := hE.2 G'' E'' hE'' f
  exact Hom.isEquivalence_of_hom f g

/-!

## B. Maximality of equivalent extensions

Equivalent extensions describe the same physics, so maximality depends only on the equivalence
class. In the catalogue each maximal extension is listed once, up to equivalence.

-/

/-- Of two equivalent semisimple extensions, one is maximal exactly when the other is. -/
lemma Hom.IsEquivalence.isMaximal_iff {f : Hom E' E} (hf : f.IsEquivalence) :
    E'.IsMaximal ↔ E.IsMaximal := by
  rw [SemisimpleExtension.isMaximal_iff, SemisimpleExtension.isMaximal_iff,
    hf.isAnomalyFree_iff]
  refine and_congr_right fun _ => ⟨fun h G'' _ _ _ E'' hE'' g => ?_,
    fun h G'' _ _ _ E'' hE'' g => ?_⟩
  · have hgf := h G'' E'' hE'' (g.comp f)
    rw [Hom.isEquivalence_iff, Hom.comp_toLieHom, LieHom.coe_comp] at hgf
    exact hgf.of_comp
  · have hgf := h G'' E'' hE'' (g.comp (f.symm hf))
    rw [Hom.isEquivalence_iff, Hom.comp_toLieHom, LieHom.coe_comp] at hgf
    exact hgf.of_comp

/-- An anomaly-free extension containing a maximal extension is maximal too: it is equivalent to
  the maximal one. -/
lemma IsMaximal.of_hom (hE : E.IsMaximal) (f : Hom E E')
    (hE' : E'.fermionRepresentation.IsAnomalyFree) : E'.IsMaximal :=
  (hE.isEquivalence f hE').isMaximal_iff.mp hE

end SemisimpleExtension
