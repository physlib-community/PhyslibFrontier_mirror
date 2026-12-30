/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Fourier.Circle
public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Group.Prod
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityMode
/-!

# Irreducibility of the continuous-spin representations

## i. Overview

A unitary representation on a Hilbert space is irreducible when its only closed invariant
subspaces are zero and the whole space. Wigner's classification lists the irreducible unitary
representations of the Poincaré group. So the continuous-spin representations of the lifted
massless little group (`Lorentz.Vector.continuousSpinL2Representation`) belong to it only if they
are irreducible. This module shows that they are, at every nonzero radius `μ`. The measure `ν` on
the circle of directions must be unchanged by rotations and s-finite, as Mathlib's Haar measure on
the circle is.

The proof uses the two kinds of little-group elements separately. A null rotation multiplies a
state at each direction `u` by a plane-wave phase `exp(μ Re(u⁻¹ z) I)`, with `I` the imaginary
unit. Take a state orthogonal to all null-rotated copies of another state. Then every such phase
integrates to zero against the pointwise overlap of the two states. For nonzero radius these
phases span a dense set of continuous functions on the circle
(`Circle.ae_eq_zero_of_forall_integral_exp_mul_eq_zero`). So the two states are never both nonzero
at the same direction, up to a set of measure zero.

An axial rotation rotates the circle of directions. Every rotation of the circle is reached in this
way. If one state is orthogonal to all little-group transforms of the other, then every rotation
moves the directions where the second state is nonzero off those where the first is nonzero.
Integrating over all rotations shows that one of the two sets of directions has measure zero
(`MeasureTheory.measure_eq_zero_or_measure_eq_zero_of_forall_measure_preimage_mul_right_inter`).

So the little-group transforms of any nonzero state span a dense subspace. In other words, every
nonzero state is cyclic. A closed invariant subspace containing a nonzero state is therefore the
whole space.

At zero radius the null rotations act trivially. Then each power `u ^ k` of the direction spans an
invariant line, which carries a helicity representation. For a finite nonzero measure each line is
closed and proper. Thus nonzero radius is necessary as well as sufficient for irreducibility.

## ii. Key results

- `ae_eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_nullRotation` :
  a state orthogonal to all null-rotated copies of another vanishes almost everywhere the other
  does not.
- `Lorentz.Vector.eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_eq_zero` :
  if one state is orthogonal to all little-group transforms of another, one of the two is zero.
- `Lorentz.Vector.topologicalClosure_span_range_continuousSpinL2Representation_eq_top` : the
  little-group transforms of a nonzero state span a dense subspace.
- `Lorentz.Vector.eq_bot_or_eq_top_of_isClosed_of_forall_continuousSpinL2Representation_mem` :
  at nonzero radius the only closed invariant subspaces are zero and the whole space.
- `Lorentz.Vector.forall_eq_bot_or_eq_top_of_continuousSpinL2Representation_iff` : for a finite
  nonzero measure irreducibility is equivalent to nonzero radius.

## iii. Table of contents

- A. Orthogonality to all null-rotated states
- B. Rotations of the circle of directions
- C. Cyclic states and irreducibility
- D. The zero-radius exception

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, the irreducible infinite-spin representations, induced from the orbit
  of the circle of radius `μ`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Wikipedia, Unitary representation, irreducible unitary representations and closed invariant
  subspaces.
  <https://en.wikipedia.org/wiki/Unitary_representation#Formal_definitions>.
  [ref: wikipedia_unitary_representation]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup MeasureTheory

variable {c : SpeedOfLight} {E : ℝ} {ν : Measure Circle} [ν.IsMulLeftInvariant]

/-!

## A. Orthogonality to all null-rotated states

-/

/-- At nonzero radius `μ`, a state `g` orthogonal to all null-rotated copies of a state `f`
vanishes at almost every direction where `f` does not. -/
lemma ae_eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_nullRotation
    (hE : E ≠ 0) {μ : ℝ} (hμ : μ ≠ 0) (n : ℤ) {f g : Lp ℂ 2 ν}
    (h : ∀ z, inner ℂ g (continuousSpinL2Representation c hE μ n ν (nullRotation c hE z) f) = 0) :
    ∀ᵐ u ∂ν, f u = 0 ∨ g u = 0 := by
  have h0 := Circle.ae_eq_zero_of_forall_integral_exp_mul_eq_zero hμ (L2.integrable_inner g f)
    fun z => by rw [← inner_continuousSpinL2Representation_nullRotation (c := c) hE μ n z f g, h z]
  filter_upwards [h0] with u hu
  simpa [RCLike.inner_apply, or_comm] using hu

/-!

## B. Rotations of the circle of directions

-/

/-- If every axial rotation of a state `f` vanishes at almost every direction where a state `g`
does not, then `f` or `g` is zero. -/
lemma eq_zero_or_eq_zero_of_forall_ae_continuousSpinL2Representation_axialRotation [SFinite ν]
    (hE : E ≠ 0) (μ : ℝ) (n : ℤ) {f g : Lp ℂ 2 ν}
    (h : ∀ w, ∀ᵐ u ∂ν,
      continuousSpinL2Representation c hE μ n ν (axialRotation c hE w) f u = 0 ∨ g u = 0) :
    f = 0 ∨ g = 0 := by
  have hs : MeasurableSet {u | f u ≠ 0} :=
    (Lp.stronglyMeasurable f).measurable (measurableSet_singleton 0).compl
  have ht : MeasurableSet {u | g u ≠ 0} :=
    (Lp.stronglyMeasurable g).measurable (measurableSet_singleton 0).compl
  have key (v : Circle) : ν ((fun u => u * v) ⁻¹' {u | f u ≠ 0} ∩ {u | g u ≠ 0}) = 0 := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h (Circle.exp (-(θ / 2))), coeFn_continuousSpinL2Representation_axialRotation
      (c := c) hE μ n (Circle.exp (-(θ / 2))) f] with u hu hu'
    have hv : (Circle.exp (-(θ / 2)))⁻¹ ^ 2 * u = u * Circle.exp θ := by
      rw [Circle.exp_neg, inv_inv, sq, ← Circle.exp_add, add_halves, mul_comm]
    rw [hu', hv] at hu
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_and_or, not_not]
    rcases hu with hu | hu
    · exact Or.inl ((mul_eq_zero.1 hu).resolve_left (zpow_ne_zero _ (Circle.coe_ne_zero _)))
    · exact Or.inr hu
  rcases measure_eq_zero_or_measure_eq_zero_of_forall_measure_preimage_mul_right_inter hs ht key
    with h0 | h0
  · refine Or.inl (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
    simpa using hu
  · refine Or.inr (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
    simpa using hu

/-!

## C. Cyclic states and irreducibility

-/

section

variable [SFinite ν]

/-- At nonzero radius `μ`, if a state `g` is orthogonal to every little-group transform of a state
`f`, then `f` or `g` is zero. -/
lemma eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_eq_zero (hE : E ≠ 0)
    {μ : ℝ} (hμ : μ ≠ 0) (n : ℤ) {f g : Lp ℂ 2 ν}
    (h : ∀ A, inner ℂ g (continuousSpinL2Representation c hE μ n ν A f) = 0) :
    f = 0 ∨ g = 0 := by
  refine eq_zero_or_eq_zero_of_forall_ae_continuousSpinL2Representation_axialRotation (c := c)
    hE μ n fun w =>
      ae_eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_nullRotation (c := c)
        hE hμ n fun z => ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  exact h _

/-- At nonzero radius `μ`, the little-group transforms of a nonzero state span a dense subspace of
the Hilbert space. -/
lemma topologicalClosure_span_range_continuousSpinL2Representation_eq_top (hE : E ≠ 0)
    {μ : ℝ} (hμ : μ ≠ 0) (n : ℤ) {f : Lp ℂ 2 ν} (hf : f ≠ 0) :
    (Submodule.span ℂ (Set.range fun A =>
      continuousSpinL2Representation c hE μ n ν A f)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  refine (eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_eq_zero (c := c) hE
    hμ n fun A => ?_).resolve_left hf
  exact (Submodule.mem_orthogonal' _ g).1 hg _ (Submodule.subset_span ⟨A, rfl⟩)

/-- At nonzero radius `μ`, the only closed subspaces invariant under the continuous-spin
representation are zero and the whole Hilbert space. -/
lemma eq_bot_or_eq_top_of_isClosed_of_forall_continuousSpinL2Representation_mem (hE : E ≠ 0)
    {μ : ℝ} (hμ : μ ≠ 0) (n : ℤ) (W : Submodule ℂ (Lp ℂ 2 ν)) (hW : IsClosed (W : Set (Lp ℂ 2 ν)))
    (hinv : ∀ A, ∀ f ∈ W, continuousSpinL2Representation c hE μ n ν A f ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨f, hfW, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine top_le_iff.1 ?_
  rw [← topologicalClosure_span_range_continuousSpinL2Representation_eq_top (c := c) hE hμ n hf]
  refine Submodule.topologicalClosure_minimal _ ?_ hW
  rw [Submodule.span_le]
  rintro - ⟨A, rfl⟩
  exact hinv A f hfW

end

/-!

## D. The zero-radius exception

-/

variable [IsFiniteMeasure ν] [NeZero ν]

/-- For a finite nonzero rotation-invariant measure the continuous-spin representation of the
lifted little group is irreducible exactly at nonzero radius. -/
lemma forall_eq_bot_or_eq_top_of_continuousSpinL2Representation_iff (hE : E ≠ 0)
    (μ : ℝ) (n : ℤ) :
    (∀ W : Submodule ℂ (Lp ℂ 2 ν), IsClosed (W : Set (Lp ℂ 2 ν)) →
      (∀ A, ∀ f ∈ W, continuousSpinL2Representation c hE μ n ν A f ∈ W) →
      W = ⊥ ∨ W = ⊤) ↔ μ ≠ 0 := by
  refine ⟨fun h hμ => ?_, fun hμ =>
    eq_bot_or_eq_top_of_isClosed_of_forall_continuousSpinL2Representation_mem hE hμ n⟩
  subst μ
  have hw := h (helicityMode c ν hE n 0).range.toSubmodule (isClosed_range_helicityMode hE n 0)
    fun A _ hf => (helicityMode c ν hE n 0).range.apply_mem_toSubmodule A hf
  exact hw.elim (range_helicityMode_ne_bot hE n 0) (range_helicityMode_ne_top hE n 0)

end Vector

end Lorentz
