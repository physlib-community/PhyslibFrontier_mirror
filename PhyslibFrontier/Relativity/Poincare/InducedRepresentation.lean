/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import PhyslibFrontier.Relativity.Poincare.TranslationPhase
public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Group.Action
/-!

# The induced representation of the Poincaré cover

## i. Overview

Wigner built the one-particle states of a relativistic particle from two pieces of data: an
orbit of four-momenta, and the way the spin transforms when the momentum is held fixed. A state
is a wave function `ψ` that gives, at each four-momentum `k` on the orbit, a vector `ψ k` of an
internal spin space `V`. The spin space carries a representation `D` of the lifted little group of
a reference momentum `q` on the orbit. For a massive particle this is a representation of `SU(2)`,
and the dimension of `V` counts the spin states.

A Poincaré transformation `g` moves each momentum by its Lorentz transformation
`toRestrictedLorentzGroup g.lorentz`. So the new wave function at `k` is built from the old one
at the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k` that is moved to `k`. Its spin is
turned by the Wigner element `Lorentz.ISL2C.wignerElement` of `g` at that momentum, which lies in
the little group. The Wigner element is built from standard Lorentz transformations
`Lorentz.ISL2C.StandardLorentzTransformation`. The translation of `g` multiplies the wave function
by the phase `Lorentz.ISL2C.translationPhase`. This defines the induced representation,
`Lorentz.ISL2C.inducedRepresentation`. The cocycle laws of the Wigner element and of the phase
make it a representation of `ISL(2, ℂ)`.

This module covers the construction on wave functions that are arbitrary functions on the orbit.
We prove what the construction needs from the algebra:

- the transformed wave function is nonzero exactly at the moved momenta where the old one was
  nonzero;
- translations act by the plane-wave phase of each momentum;
- at the reference momentum, the little group acts on the spin by the representation `D`;
- if `D` preserves the length of spin vectors, so does the induced representation at each
  momentum;
- changing the standard transformations gives an equivalent representation: any two choices
  differ by a turn of the spin frame at each momentum, which intertwines the two induced
  representations;
- for spin zero there is no spin to turn: a transformation only moves the momentum and
  multiplies by the translation phase;
- a sum of two spin representations induces the sum of the two induced representations, so the
  two kinds of spin states are never mixed.

The one-particle Hilbert space consists of the square-integrable wave functions, for a
Lorentz-invariant measure on the orbit. The last two sections prepare it. A Poincaré
transformation moves the momenta, and the invariant measure is unchanged by this move. So wave
functions that agree at almost every momentum still do so after the transformation. Suppose the
standard transformations depend measurably on the momentum, and `D` is continuous and unitary.
Then measurable wave functions stay measurable, and the `Lᵖ` norm is kept. The Euclidean norm of
a four-momentum grows at most by a fixed factor under a Lorentz transformation. So the moments of
a wave function, the integrals of a power of `‖k‖` times its length, stay finite. The same holds for
the change between two measurable choices of standard transformations. The representation on the
Hilbert space itself is `Lorentz.ISL2C.inducedUnitaryRepresentation`.

## ii. Key results

- `Lorentz.ISL2C.inducedRepresentation` : Wigner's induced representation of `ISL(2, ℂ)` on wave
  functions over a momentum orbit.
- `Lorentz.ISL2C.inducedRepresentation_ofTranslation_apply` : a translation multiplies the wave
  function by the phase of each momentum.
- `Lorentz.ISL2C.inducedRepresentation_ofSL2C_apply_of_mem_comap_stabilizer` : at the reference
  momentum, the little group acts by the spin representation.
- `Lorentz.ISL2C.norm_inducedRepresentation_apply` : unitary spin representations give
  transformations that preserve the length of the spin vector at each momentum.
- `Lorentz.ISL2C.inducedRepresentation_mulRight` : changing the spin frame by little-group
  elements intertwines the induced representations.
- `Lorentz.ISL2C.inducedRepresentationEquiv` : the induced representations of any two choices
  of standard transformations are equivalent.
- `Lorentz.ISL2C.inducedRepresentationEquiv_trans` : these equivalences compose.
- `Lorentz.ISL2C.inducedRepresentation_trivial_apply` : the induced representation for spin zero.
- `Lorentz.ISL2C.inducedRepresentation_prod_apply` : a sum of spin representations induces the
  sum of the induced representations.
- `Lorentz.ISL2C.inducedRepresentation_ae_eq` : wave functions equal almost everywhere stay so.
- `Lorentz.ISL2C.eLpNorm_inducedRepresentation` : the `Lᵖ` norm of a wave function is kept.
- `Lorentz.ISL2C.memLp_inducedRepresentation` : square-integrable wave functions stay square
  integrable.
- `Lorentz.ISL2C.integrable_pow_mul_norm_inducedRepresentation` : wave functions with finite
  moments keep them.
- `Lorentz.ISL2C.memLp_inducedRepresentationEquiv` : changing the standard transformations keeps
  wave functions square integrable.

## iii. Table of contents

- A. The induced representation
- B. Translations and Lorentz transformations
- C. Unitarity and changes of spin frame
- D. Independence of the choice of standard transformations
- E. Spin zero
- F. Sums of spin representations
- G. Square-integrable wave functions
- H. Changing the standard transformations of square-integrable wave functions

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation. They work with
  momentum eigenstates; the wave functions here are their components.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the remark on the Poincaré-invariant scalar product with the invariant
  measure on the mass shell.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, pp. 184–193, the reduction of the representations of the inhomogeneous
  Lorentz group to representations of the little group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/184>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. The momentum orbit and the representation of the little
  group together fix the representation of the Poincaré group up to equivalence.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup
open scoped Lorentz.Vector

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {q : Vector 3}

/-!

## A. The induced representation

-/

/-- Wigner's induced representation of `ISL(2, ℂ)` on wave functions over the momentum orbit of
the reference momentum `q`, with values in the spin space `V`. This is Wigner, 1939, section 6,
and Bekaert and Boulanger, section 3.1. Here `ℏ` is the reduced Planck constant. The lifted
standard Lorentz transformations `L` take `q` to each momentum on the orbit, and `D` is a
representation of the lifted little group of `q` on the spin space.

Let `k'` be the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`, which the Poincaré
transformation `g` moves to `k`. Then `g` sends the wave function `ψ` to the wave function whose
value at `k` is `translationPhase ℏ g k' • D (wignerElement L g k') (ψ k')`. Here `D` is evaluated
at the Wigner element, viewed as an element of the lifted little group of `q`. -/
noncomputable def inducedRepresentation (ℏ : ℝ) (L : StandardLorentzTransformation q)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V) :
    Representation ℂ ISL2C (MulAction.orbit (restricted 3) q → V) where
  toFun g :=
    { toFun ψ k := (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
          D ⟨wignerElement L g (toRestrictedLorentzGroup g⁻¹.lorentz • k),
            L.wignerElement_mem_comap_stabilizer g
              (toRestrictedLorentzGroup g⁻¹.lorentz • k).2⟩
            (ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k))
      map_add' ψ φ := by
        funext k
        rw [Pi.add_apply, Pi.add_apply, map_add, smul_add]
      map_smul' a ψ := by
        funext k
        rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm, RingHom.id_apply] }
  map_one' := by
    ext ψ k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, lorentz_one,
      inv_one, map_one, one_smul, translationPhase_one, Circle.coe_one, wignerElement_one]
    exact LinearMap.congr_fun (map_one D) (ψ k)
  map_mul' g h := by
    ext ψ k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, mul_inv_rev, lorentz_mul,
      map_mul, mul_smul, MulAction.orbit.coe_smul]
    have hh : momentumAction.smul h (toRestrictedLorentzGroup h⁻¹.lorentz •
        toRestrictedLorentzGroup g⁻¹.lorentz • (k : Vector 3)) =
        toRestrictedLorentzGroup g⁻¹.lorentz • (k : Vector 3) :=
      momentumAction_smul_inv_smul h _
    simp only [translationPhase_mul, wignerElement_mul, hh]
    rw [Circle.coe_mul, mul_smul, map_smul]
    congr 2
    exact LinearMap.congr_fun (map_mul D
      ⟨_, L.wignerElement_mem_comap_stabilizer g
        (toRestrictedLorentzGroup g⁻¹.lorentz • k).2⟩
      ⟨_, L.wignerElement_mem_comap_stabilizer h
        (toRestrictedLorentzGroup h⁻¹.lorentz • toRestrictedLorentzGroup g⁻¹.lorentz • k).2⟩) _

variable (ℏ : ℝ) (L : StandardLorentzTransformation q)
  (D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V)

/-- The transformed wave function at the momentum `k`. It is the old wave function at the
momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`, which the Poincaré transformation `g` moves
to `k`. It is turned by the Wigner element there and multiplied by the translation phase. -/
lemma inducedRepresentation_apply (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → V)
    (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L D g ψ k =
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        D ⟨wignerElement L g (toRestrictedLorentzGroup g⁻¹.lorentz • k),
          L.wignerElement_mem_comap_stabilizer g
            (toRestrictedLorentzGroup g⁻¹.lorentz • k).2⟩
          (ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := rfl

/-- The transformed wave function vanishes at the momentum `k` exactly when the old wave function
vanishes at the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`, which the Poincaré
transformation `g` moves to `k`. The translation phase is never zero, and the spin is turned by an
invertible map. -/
lemma inducedRepresentation_apply_eq_zero_iff (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → V) (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L D g ψ k = 0 ↔ ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k) = 0 := by
  rw [inducedRepresentation_apply, smul_eq_zero_iff_right (Circle.coe_ne_zero _),
    map_eq_zero_iff _ (D.apply_bijective _).injective]

/-!

## B. Translations and Lorentz transformations

-/

/-- A translation by `a` multiplies the wave function at each momentum `k` by the plane-wave
phase `exp(i ⟪k, a⟫ₘ / ℏ)`, with `ℏ` the reduced Planck constant. The spin is untouched. So the
states of definite momentum are the eigenstates of the translations. -/
lemma inducedRepresentation_ofTranslation_apply (a : SpaceTime 3)
    (ψ : MulAction.orbit (restricted 3) q → V) (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L D (ofTranslation a) ψ k =
      (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • ψ k := by
  simp only [inducedRepresentation_apply, lorentz_inv, lorentz_ofTranslation, inv_one, map_one,
    one_smul, translationPhase_ofTranslation, wignerElement_ofTranslation]
  exact congrArg _ (LinearMap.congr_fun (map_one D) (ψ k))

/-- A pure Lorentz transformation, given by the `SL(2, ℂ)` matrix `A`, has no translation phase.
It only moves the momentum and turns the spin by the Wigner element. -/
lemma inducedRepresentation_ofSL2C_apply (A : SL(2, ℂ))
    (ψ : MulAction.orbit (restricted 3) q → V) (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L D (ofSL2C A) ψ k =
      D ⟨wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k),
          L.wignerElement_mem_comap_stabilizer (ofSL2C A)
            (toRestrictedLorentzGroup A⁻¹ • k).2⟩
        (ψ (toRestrictedLorentzGroup A⁻¹ • k)) := by
  simp only [inducedRepresentation_apply, translationPhase_ofSL2C, Circle.coe_one, one_smul,
    lorentz_inv, lorentz_ofSL2C]

/-- Take the standard transformation at the reference momentum `q` to be the identity. Then an
`SL(2, ℂ)` matrix `A` of the lifted little group of `q` acts on the wave function at `q` by the
spin representation `D` alone. For a massive particle at rest, this says a rotation turns its spin
by `D`. So `D` is the spin of the particle, and the induced representation extends it to all
momenta on the orbit. -/
lemma inducedRepresentation_ofSL2C_apply_of_mem_comap_stabilizer (hq : L q = 1)
    (A : SL(2, ℂ))
    (hA : A ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
    (ψ : MulAction.orbit (restricted 3) q → V) :
    inducedRepresentation ℏ L D (ofSL2C A) ψ ⟨q, MulAction.mem_orbit_self q⟩ =
      D ⟨A, hA⟩ (ψ ⟨q, MulAction.mem_orbit_self q⟩) := by
  have hAq : toRestrictedLorentzGroup A • q = q :=
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp hA)
  have hAq' : toRestrictedLorentzGroup A⁻¹ • q = q := by rw [map_inv, inv_smul_eq_iff, hAq]
  have hk : toRestrictedLorentzGroup A⁻¹ • (⟨q, MulAction.mem_orbit_self q⟩ :
      MulAction.orbit (restricted 3) q) = ⟨q, MulAction.mem_orbit_self q⟩ :=
    Subtype.ext hAq'
  rw [inducedRepresentation_ofSL2C_apply]
  simp only [hk]
  congr 2
  ext1
  have hW := lorentz_eq_mul_wignerElement L (ofSL2C A) q
  rw [momentumAction_smul, lorentz_ofSL2C, hAq, hq, inv_one, one_mul, mul_one] at hW
  simp only [hAq', ← hW]

/-- Multiply the wave function at each four-momentum `k` by `⟪k, a⟫ₘ`, the component of `k`
along the four-vector `a`. Then apply the Poincaré transformation `g`. The result at `k` is the
transformed wave function at `k` times `⟪k, toLorentzGroup g.lorentz • a⟫ₘ`. -/
lemma inducedRepresentation_minkowskiProduct_smul_apply (g : ISL2C) (a : SpaceTime 3)
    (ψ : MulAction.orbit (restricted 3) q → V) (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L D g (fun k => (⟪(k : Vector 3), a⟫ₘ : ℂ) • ψ k) k =
      (⟪(k : Vector 3), toLorentzGroup g.lorentz • a⟫ₘ : ℂ) •
        inducedRepresentation ℏ L D g ψ k := by
  rw [inducedRepresentation_apply, inducedRepresentation_apply, map_smul, smul_comm,
    lorentz_inv, ← Vector.minkowskiProduct_invariant _ _ (toLorentzGroup g.lorentz),
    toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul]

/-!

## C. Unitarity and changes of spin frame

-/

/-- Suppose the spin representation `D` is unitary, so it keeps the length of every spin vector.
Then the transformed wave function at the momentum `k` has the same length as the old one at the
momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`, which the Poincaré transformation `g` moves
to `k`. The translation phase has modulus one. Together with a Lorentz-invariant measure on the
orbit, this makes the induced representation unitary. -/
lemma norm_inducedRepresentation_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : ∀ W v, ‖D W v‖ = ‖v‖) (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → E)
    (k : MulAction.orbit (restricted 3) q) :
    ‖inducedRepresentation ℏ L D g ψ k‖ = ‖ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k)‖ := by
  rw [inducedRepresentation_apply, norm_smul, Circle.norm_coe, one_mul, hD]

/-- Change the standard Lorentz transformations from `L k` to `L k * R k` at each momentum `k`,
where `R k` is in the lifted little group. This changes the spin frame at `k` by `R k`. Let `D` be
the spin representation of the lifted little group. In the new frame the wave function `ψ` has
spin components `D (R k)⁻¹ (ψ k)`. The induced
representations built from the two choices agree after this change of frame. Any two choices
differ in this way (`StandardLorentzTransformation.mulRight_inv_mul`), so this lemma proves that
the equivalence `inducedRepresentationEquiv` intertwines the two induced representations. -/
lemma inducedRepresentation_mulRight (R : Vector 3 → SL(2, ℂ))
    (hR : ∀ p ∈ MulAction.orbit (restricted 3) q,
      R p ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
    (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → V)
    (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ (L.mulRight R hR) D g
        (fun k' => D ⟨(R k')⁻¹, inv_mem (hR k' k'.2)⟩ (ψ k')) k =
      D ⟨(R k)⁻¹, inv_mem (hR k k.2)⟩ (inducedRepresentation ℏ L D g ψ k) := by
  have hg : momentumAction.smul g (toRestrictedLorentzGroup g⁻¹.lorentz • (k : Vector 3)) = k :=
    momentumAction_smul_inv_smul g k
  rw [inducedRepresentation_apply, inducedRepresentation_apply, map_smul]
  congr 1
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 2
  ext1
  simp only [Subgroup.coe_mul, MulAction.orbit.coe_smul, L.wignerElement_mulRight, hg, mul_assoc,
    mul_inv_cancel, mul_one]

/-!

## D. Independence of the choice of standard transformations

-/

/-- The induced representations built from two choices `L` and `L'` of standard Lorentz
transformations are equivalent. Here `ℏ` is the reduced Planck constant and `D` is the spin
representation of the lifted little group. The two choices differ at each momentum `k` by a turn
of the spin frame. The equivalence turns the spin of the wave function at `k` by
`D ((L' k)⁻¹ * L k)`. Here `(L' k)⁻¹ * L k` is the lifted little-group element that first applies
`L k`, taking the reference momentum to `k`, and then undoes `L' k`. So the particle described by
the induced representation does not depend on which standard transformations are chosen. -/
noncomputable def inducedRepresentationEquiv (L' : StandardLorentzTransformation q) :
    (inducedRepresentation ℏ L D).Equiv (inducedRepresentation ℏ L' D) :=
  Representation.Equiv.mk
    { toFun ψ k := D ⟨(L' k)⁻¹ * L k, L'.inv_mul_mem_comap_stabilizer L k.2⟩ (ψ k)
      invFun ψ k := D ⟨(L k)⁻¹ * L' k, L.inv_mul_mem_comap_stabilizer L' k.2⟩ (ψ k)
      map_add' ψ φ := by
        funext k
        exact map_add _ _ _
      map_smul' a ψ := by
        funext k
        exact map_smul _ _ _
      left_inv ψ := funext fun k =>
        (L.representation_inv_mul_apply_inv_mul_apply L' L D k.2 (ψ k)).trans
          (L.representation_inv_mul_self_apply D k.2 (ψ k))
      right_inv ψ := funext fun k =>
        (L'.representation_inv_mul_apply_inv_mul_apply L L' D k.2 (ψ k)).trans
          (L'.representation_inv_mul_self_apply D k.2 (ψ k)) }
    (fun g => by
      refine LinearMap.ext fun ψ => funext fun k => ?_
      have h := inducedRepresentation_mulRight ℏ L D (fun p => (L p)⁻¹ * L' p)
        (fun _ hp => L.inv_mul_mem_comap_stabilizer L' hp) g ψ k
      rw [L.mulRight_inv_mul L'] at h
      simp only [mul_inv_rev, inv_inv] at h
      exact h.symm)

/-- The equivalence between the induced representations of two choices `L` and `L'` of standard
Lorentz transformations turns the spin of the wave function at each momentum `k` by the spin
representation `D` of the little-group element `(L' k)⁻¹ * L k`. -/
lemma inducedRepresentationEquiv_apply (L' : StandardLorentzTransformation q)
    (ψ : MulAction.orbit (restricted 3) q → V) (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentationEquiv ℏ L D L' ψ k =
      D ⟨(L' k)⁻¹ * L k, L'.inv_mul_mem_comap_stabilizer L k.2⟩ (ψ k) := rfl

/-- At a momentum where the two choices of standard Lorentz transformations agree, the spin frames
agree too. There the equivalence leaves the wave function unchanged. -/
lemma inducedRepresentationEquiv_apply_of_apply_eq (L' : StandardLorentzTransformation q)
    (ψ : MulAction.orbit (restricted 3) q → V) {k : MulAction.orbit (restricted 3) q}
    (hk : L k = L' k) :
    inducedRepresentationEquiv ℏ L D L' ψ k = ψ k := by
  rw [inducedRepresentationEquiv_apply]
  convert L'.representation_inv_mul_self_apply D k.2 (ψ k) using 4
  rw [hk]

/-- Comparing a choice of standard Lorentz transformations with itself turns no spin frame. The
equivalence is the identity. -/
@[simp]
lemma inducedRepresentationEquiv_self :
    inducedRepresentationEquiv ℏ L D L = Representation.Equiv.refl _ := by
  ext ψ k
  exact inducedRepresentationEquiv_apply_of_apply_eq ℏ L D L ψ rfl

/-- Going back from the choice `L'` of standard Lorentz transformations to the choice `L` undoes
the change of spin frame. The inverse equivalence is the one for the two choices swapped. -/
lemma inducedRepresentationEquiv_symm (L' : StandardLorentzTransformation q) :
    (inducedRepresentationEquiv ℏ L D L').symm = inducedRepresentationEquiv ℏ L' D L := rfl

/-- Changing the standard Lorentz transformations from `L` to `L'` and then from `L'` to `L''` is
the same as changing them from `L` to `L''` directly. The turns of the spin frame at each
momentum compose. -/
lemma inducedRepresentationEquiv_trans (L' L'' : StandardLorentzTransformation q) :
    (inducedRepresentationEquiv ℏ L D L').trans (inducedRepresentationEquiv ℏ L' D L'') =
      inducedRepresentationEquiv ℏ L D L'' := by
  ext ψ k
  exact L.representation_inv_mul_apply_inv_mul_apply L' L'' D k.2 (ψ k)

/-- Suppose the spin representation `D` is unitary, so it keeps the length of every spin vector.
Then changing the standard Lorentz transformations keeps the length of the wave function at each
momentum. -/
lemma norm_inducedRepresentationEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : ∀ W v, ‖D W v‖ = ‖v‖) (L' : StandardLorentzTransformation q)
    (ψ : MulAction.orbit (restricted 3) q → E) (k : MulAction.orbit (restricted 3) q) :
    ‖inducedRepresentationEquiv ℏ L D L' ψ k‖ = ‖ψ k‖ := by
  rw [inducedRepresentationEquiv_apply, hD]

/-!

## E. Spin zero

-/

/-- A particle of spin zero has no spin to turn: the little group acts trivially on its spin
space. Then a Poincaré transformation `g` only moves the momentum and multiplies by the
translation phase. The new wave function at the momentum `k` is the old one at the momentum
`toRestrictedLorentzGroup g⁻¹.lorentz • k`, which `g` moves to `k`, times the translation phase
there. -/
lemma inducedRepresentation_trivial_apply (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → V)
    (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L (Representation.trivial ℂ _ V) g ψ k =
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k) := rfl

/-!

## F. Sums of spin representations

-/

/-- A sum of two spin representations induces the sum of the two induced representations. Here
`D` and `D'` are spin representations on the spin spaces `V` and `V'`, and the wave function `ψ`
takes values in pairs. A Poincaré transformation `g` turns each component of the pair separately,
by the induced representation of `D` or of `D'`. So no Poincaré transformation mixes the two
kinds of spin states. For example, the two helicities of a massless Dirac particle are never
mixed. -/
lemma inducedRepresentation_prod_apply {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (D' : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V')
    (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → V × V')
    (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentation ℏ L (D.prod D') g ψ k =
      (inducedRepresentation ℏ L D g (fun p => (ψ p).1) k,
        inducedRepresentation ℏ L D' g (fun p => (ψ p).2) k) := rfl

/-!

## G. Square-integrable wave functions

-/

section SquareIntegrable

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure (MulAction.orbit (restricted 3) q)}
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]

/-- Take a Lorentz-invariant measure `μ` on the orbit. Two wave functions that agree at almost
every momentum still agree at almost every momentum after a Poincaré transformation `g`. The
transformation moves the momenta, and the invariant measure gives no weight to the image of a set
of measure zero. So the induced representation acts on wave functions up to such sets, as needed
for the Hilbert space of square-integrable wave functions. -/
lemma inducedRepresentation_ae_eq (g : ISL2C) {ψ φ : MulAction.orbit (restricted 3) q → V}
    (h : ψ =ᵐ[μ] φ) :
    inducedRepresentation ℏ L D g ψ =ᵐ[μ] inducedRepresentation ℏ L D g φ := by
  have hΛ := (measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz)
    μ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hΛ] with k hk
  rw [Function.comp_apply, Function.comp_apply] at hk
  rw [inducedRepresentation_apply, inducedRepresentation_apply, hk]

/-- Take a Lorentz-invariant measure `μ` on the orbit. Suppose the matrices of the standard
Lorentz transformations `L` depend measurably on the four-momentum, and the spin representation
`D` is continuous. Then every Poincaré transformation `g` sends a measurable wave function to a
measurable one. Here measurable means almost everywhere strongly measurable for `μ`. -/
lemma aestronglyMeasurable_inducedRepresentation (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (g : ISL2C) {ψ : MulAction.orbit (restricted 3) q → E} (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (inducedRepresentation ℏ L D g ψ) μ := by
  let F : MulAction.orbit (restricted 3) q → E := fun k => (translationPhase ℏ g k : ℂ) •
    D ⟨wignerElement L g k, L.wignerElement_mem_comap_stabilizer g k.2⟩ (ψ k)
  have hF : AEStronglyMeasurable F μ :=
    (continuous_subtypeVal.comp ((continuous_translationPhase ℏ g).comp
      continuous_subtypeVal)).aestronglyMeasurable.smul
      (hD.comp_aestronglyMeasurable ((L.aestronglyMeasurable_wignerElement hL g μ).prodMk hψ))
  have he : inducedRepresentation ℏ L D g ψ =
      F ∘ fun k => toRestrictedLorentzGroup g⁻¹.lorentz • k :=
    funext fun k => inducedRepresentation_apply ℏ L D g ψ k
  rw [he]
  exact hF.comp_measurePreserving (measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz) μ)

/-- Take a Lorentz-invariant measure `μ` on the orbit. Suppose the matrices of the standard
Lorentz transformations `L` depend measurably on the four-momentum, and the spin representation
`D` is continuous and unitary. Then every Poincaré transformation `g` keeps the `Lᵖ` norm of a
measurable wave function, for every exponent `p`. For `p = 2` this is the norm of the Hilbert
space of one-particle states, so the induced representation is unitary. The length of the
transformed wave function at each momentum is that of the old one at the moved momentum. The
measure is unchanged by this move. -/
lemma eLpNorm_inducedRepresentation (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (g : ISL2C) {ψ : MulAction.orbit (restricted 3) q → E}
    (hψ : AEStronglyMeasurable ψ μ) (p : ENNReal) :
    eLpNorm (inducedRepresentation ℏ L D g ψ) p μ = eLpNorm ψ p μ := by
  have hΛ := measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz) μ
  rw [← eLpNorm_comp_measurePreserving hψ hΛ]
  exact eLpNorm_congr_norm_ae (aestronglyMeasurable_inducedRepresentation ℏ L hL D hD g hψ)
    (hψ.comp_measurePreserving hΛ) (ae_of_all _ (norm_inducedRepresentation_apply ℏ L D hD' g ψ))

/-- Take a Lorentz-invariant measure `μ` on the orbit. Suppose the matrices of the standard
Lorentz transformations `L` depend measurably on the four-momentum, and the spin representation
`D` is continuous and unitary. Then every Poincaré transformation `g` sends a wave function in
`Lᵖ(μ)` to one in `Lᵖ(μ)`, for every exponent `p`. For `p = 2` the square-integrable wave
functions, the one-particle states, are carried to square-integrable wave functions. -/
lemma memLp_inducedRepresentation (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (g : ISL2C) {ψ : MulAction.orbit (restricted 3) q → E}
    {p : ENNReal} (hψ : MemLp ψ p μ) :
    MemLp (inducedRepresentation ℏ L D g ψ) p μ :=
  (hψ.comp_measurePreserving (measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz)
    μ)).congr_norm
    (aestronglyMeasurable_inducedRepresentation ℏ L hL D hD g hψ.aestronglyMeasurable)
    (ae_of_all _ fun k => (norm_inducedRepresentation_apply ℏ L D hD' g ψ k).symm)

/-- Take a Lorentz-invariant measure `μ` on the orbit. Suppose the matrices of the standard
Lorentz transformations `L` depend measurably on the four-momentum, and the spin representation
`D` is continuous and unitary. Then every Poincaré transformation `g` keeps the moments of a
measurable wave function `ψ`. Here `k` is the four-momentum on the orbit, `‖k‖` its Euclidean norm
and `n` a natural number. If `‖k‖ ^ n * ‖ψ k‖` is integrable, so is `‖k‖ ^ n` times the norm of
the transformed wave function at `k`. -/
lemma integrable_pow_mul_norm_inducedRepresentation (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (g : ISL2C) {ψ : MulAction.orbit (restricted 3) q → E}
    (hψ : AEStronglyMeasurable ψ μ) {n : ℕ}
    (hn : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ ^ n * ‖ψ k‖) μ) :
    Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Vector 3)‖ ^ n * ‖inducedRepresentation ℏ L D g ψ k‖) μ := by
  set C := ‖Lorentz.Vector.actionCLM (toLorentzGroup g.lorentz)‖
  have hΛ := measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz) μ
  refine ((hΛ.integrable_comp_of_integrable hn).const_mul (C ^ n)).mono'
    (((Lorentz.Vector.aestronglyMeasurable_norm_orbit μ).pow n).mul
      (aestronglyMeasurable_inducedRepresentation ℏ L hL D hD g hψ).norm)
    (ae_of_all _ fun k => ?_)
  set p := toRestrictedLorentzGroup g⁻¹.lorentz • k
  have hk : ‖(k : Vector 3)‖ ≤ C * ‖(p : Vector 3)‖ := by
    conv_lhs => rw [← toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k,
      ← Lorentz.Vector.actionCLM_apply]
    exact (Lorentz.Vector.actionCLM (toLorentzGroup g.lorentz)).le_opNorm _
  rw [norm_mul, norm_pow, norm_norm, norm_norm, norm_inducedRepresentation_apply ℏ L D hD' g ψ k,
    Function.comp_apply, ← mul_assoc, ← mul_pow]
  gcongr

end SquareIntegrable

/-!

## H. Changing the standard transformations of square-integrable wave functions

-/

section ChangeOfStandardTransformations

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure (MulAction.orbit (restricted 3) q)}

/-- Two wave functions that agree at almost every momentum still agree at almost every momentum
after changing the standard Lorentz transformations from `L` to `L'`. The change turns the spin at
each momentum separately and does not move the momenta. -/
lemma inducedRepresentationEquiv_ae_eq (L' : StandardLorentzTransformation q)
    {ψ φ : MulAction.orbit (restricted 3) q → V} (h : ψ =ᵐ[μ] φ) :
    inducedRepresentationEquiv ℏ L D L' ψ =ᵐ[μ] inducedRepresentationEquiv ℏ L D L' φ := by
  filter_upwards [h] with k hk
  rw [inducedRepresentationEquiv_apply, inducedRepresentationEquiv_apply, hk]

/-- Take a measure `μ` on the orbit. Suppose the matrices of two choices `L` and `L'` of standard
Lorentz transformations depend measurably on the four-momentum, and the spin representation `D` is
continuous. Then changing the standard Lorentz transformations from `L` to `L'` sends a measurable
wave function to a measurable one. Here measurable means almost everywhere strongly measurable for
`μ`. -/
lemma aestronglyMeasurable_inducedRepresentationEquiv (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (L' : StandardLorentzTransformation q) (hL' : Measurable fun p => (L' p).1)
    {ψ : MulAction.orbit (restricted 3) q → E} (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (inducedRepresentationEquiv ℏ L D L' ψ) μ :=
  hD.comp_aestronglyMeasurable ((L'.aestronglyMeasurable_inv_mul L hL' hL μ).prodMk hψ)

/-- Take a measure `μ` on the orbit. Suppose the matrices of two choices `L` and `L'` of standard
Lorentz transformations depend measurably on the four-momentum, and the spin representation `D` is
continuous and unitary. Then changing the standard Lorentz transformations from `L` to `L'` keeps
the `Lᵖ` norm of a measurable wave function, for every exponent `p`. The length of the wave
function at each momentum is unchanged. -/
lemma eLpNorm_inducedRepresentationEquiv (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (L' : StandardLorentzTransformation q)
    (hL' : Measurable fun p => (L' p).1) {ψ : MulAction.orbit (restricted 3) q → E}
    (hψ : AEStronglyMeasurable ψ μ) (p : ENNReal) :
    eLpNorm (inducedRepresentationEquiv ℏ L D L' ψ) p μ = eLpNorm ψ p μ :=
  eLpNorm_congr_norm_ae (aestronglyMeasurable_inducedRepresentationEquiv ℏ L hL D hD L' hL' hψ)
    hψ (ae_of_all _ (norm_inducedRepresentationEquiv_apply ℏ L D hD' L' ψ))

/-- Take a measure `μ` on the orbit. Suppose the matrices of two choices `L` and `L'` of standard
Lorentz transformations depend measurably on the four-momentum, and the spin representation `D` is
continuous and unitary. Then changing the standard Lorentz transformations from `L` to `L'` sends a
wave function in `Lᵖ(μ)` to one in `Lᵖ(μ)`, for every exponent `p`. For `p = 2` the
one-particle states of the first description are carried to those of the second. -/
lemma memLp_inducedRepresentationEquiv (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (L' : StandardLorentzTransformation q)
    (hL' : Measurable fun p => (L' p).1) {ψ : MulAction.orbit (restricted 3) q → E}
    {p : ENNReal} (hψ : MemLp ψ p μ) :
    MemLp (inducedRepresentationEquiv ℏ L D L' ψ) p μ :=
  hψ.congr_norm
    (aestronglyMeasurable_inducedRepresentationEquiv ℏ L hL D hD L' hL' hψ.aestronglyMeasurable)
    (ae_of_all _ fun k => (norm_inducedRepresentationEquiv_apply ℏ L D hD' L' ψ k).symm)

end ChangeOfStandardTransformations

end Lorentz.ISL2C
