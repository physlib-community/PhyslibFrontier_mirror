/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import PhyslibFrontier.Relativity.Poincare.WignerElement
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Mathematics.ForMathlib.Topology.Algebra.Group.Matrix
/-!

# Standard Lorentz transformations of a momentum orbit

## i. Overview

Wigner's construction of the one-particle states starts from a reference four-momentum `q`. For
each four-momentum `p` on its orbit one chooses a Lorentz transformation `L p` that takes `q` to
`p`, the standard Lorentz transformation at `p`. For a massive particle with `q` at rest, it is
usually the pure boost to `p`. The states of momentum `p` are then defined by transporting the
states at `q` with `L p`. To keep the sign of half-integer spin, we choose the standard
transformations in the double cover `SL(2, ℂ)`.

In this module we bundle such a choice, `Lorentz.ISL2C.StandardLorentzTransformation`. Every
orbit has one, and it may be taken to be the identity at the reference momentum. It carries
Minkowski products with `q` to Minkowski products with `p`. So it carries polarizations satisfying
the Lorenz condition at `q` to polarizations satisfying it at `p`. For a massive particle with `q`
at rest, the spatial unit vectors satisfy it at rest, so they are carried to polarizations at
`p`. For a light-like `q`, a
polarization with nonzero Minkowski square stays a physical polarization at `p`, not a pure gauge
mode.

With a choice of standard transformations, the Wigner element of any transformation at any
momentum on the orbit is in the lifted little group of `q`. Multiplying the choice on the right
by little-group elements gives another choice, which changes the spin frame at each momentum.
Conversely, any two choices differ by such a change of spin frame, and we record how their Wigner
elements are related. In a spin representation of the little group, these turns of the spin frame
compose. This is what makes the induced representation independent of the choice, up to
equivalence.

The one-particle Hilbert space uses integrals over the orbit. There the Wigner elements must
depend measurably on the momentum. This holds when the matrices of the standard transformations do.
The turn of the spin frame between two such choices is then measurable too. So are the Lorentz
transformations of the standard transformations, which carry polarizations along the orbit.

The one-particle representation is strongly continuous when the spin turns only a little under a
Lorentz transformation close to the identity. This holds at each four-momentum where the matrices
of the standard transformations depend continuously on the four-momentum along the orbit.

## ii. Key results

- `Lorentz.ISL2C.StandardLorentzTransformation` : a choice of lifted standard Lorentz
  transformations for the orbit of a reference momentum.
- `Lorentz.ISL2C.StandardLorentzTransformation.exists_apply_eq_one` : a choice exists that is
  the identity at the reference momentum.
- `Lorentz.ISL2C.StandardLorentzTransformation.minkowskiProduct_toLorentzGroup_smul` : Minkowski
  products with the reference momentum are carried to Minkowski products with each momentum.
- `StandardLorentzTransformation.minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero` : for a
  massive particle, the spatial unit vectors carried from rest satisfy the Lorenz condition.
- `Lorentz.ISL2C.StandardLorentzTransformation.exists_apply_mul_toLorentzGroup_smul_ne` : for a
  light-like reference momentum, a polarization with nonzero square is carried to one that is not
  a pure gauge mode.
- `Lorentz.ISL2C.StandardLorentzTransformation.wignerElement_mem_comap_stabilizer` : the Wigner
  elements lie in the lifted little group.
- `Lorentz.ISL2C.StandardLorentzTransformation.mulRight` : changing the spin frame at each
  momentum by a little-group element.
- `Lorentz.ISL2C.StandardLorentzTransformation.mulRight_inv_mul` : any two choices differ by a
  change of spin frame.
- `Lorentz.ISL2C.StandardLorentzTransformation.inv_mul_mul_wignerElement` : how the Wigner
  elements of two choices are related.
- `Lorentz.ISL2C.StandardLorentzTransformation.representation_inv_mul_apply_inv_mul_apply` :
  the turns of the spin frame between three choices compose.
- `Lorentz.ISL2C.StandardLorentzTransformation.aestronglyMeasurable_wignerElement` : measurable
  standard transformations give measurable Wigner elements in the little group.
- `Lorentz.ISL2C.StandardLorentzTransformation.aestronglyMeasurable_inv_mul` : the turn of the
  spin frame between two measurable choices is measurable.
- `Lorentz.ISL2C.StandardLorentzTransformation.aestronglyMeasurable_toLorentzGroup` : measurable
  standard transformations give measurable Lorentz transformations.
- `Lorentz.ISL2C.StandardLorentzTransformation.tendsto_wignerElement_ofSL2C` : where the
  standard transformations are continuous, the Wigner element of a Lorentz transformation tends
  to the identity as its lift in `SL(2, ℂ)` does.

## iii. Table of contents

- A. The standard Lorentz transformations
- B. Wigner elements and changes of spin frame
- C. Comparing two choices of standard transformations
- D. Measurability on the orbit
- E. Continuity on the orbit

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (10), the standard Lorentz transformations.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. For every momentum on the orbit, a matrix of determinant
  one is chosen whose Lorentz transformation brings the reference momentum into that momentum.
  Wigner writes this matrix `a(p)`.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup
open scoped Lorentz.Vector

/-!

## A. The standard Lorentz transformations

-/

/-- A choice of lifted standard Lorentz transformations for the orbit of the reference
four-momentum `q`. At each four-momentum on the orbit it gives an `SL(2, ℂ)` matrix whose Lorentz
transformation takes `q` to that four-momentum. Off the orbit its values play no role. -/
structure StandardLorentzTransformation (q : Vector 3) where
  /-- The `SL(2, ℂ)` matrix chosen at each four-momentum. -/
  toFun : Vector 3 → SL(2, ℂ)
  /-- The matrix chosen at a four-momentum on the orbit takes the reference momentum to it. -/
  smul_eq : ∀ p ∈ MulAction.orbit (restricted 3) q, toRestrictedLorentzGroup (toFun p) • q = p

namespace StandardLorentzTransformation

variable {q : Vector 3}

/-- The standard Lorentz transformations are used as a function of the four-momentum. -/
instance : CoeFun (StandardLorentzTransformation q) (fun _ => Vector 3 → SL(2, ℂ)) :=
  ⟨toFun⟩

/-- Two choices of standard Lorentz transformations agree when they give the same `SL(2, ℂ)`
matrix at every four-momentum. -/
@[ext]
lemma ext {L L' : StandardLorentzTransformation q} (h : ∀ p, L p = L' p) : L = L' := by
  obtain ⟨f, hf⟩ := L
  obtain ⟨f', hf'⟩ := L'
  have hff' : f = f' := funext h
  subst hff'
  rfl

/-- Every orbit has standard Lorentz transformations, and they can be chosen to be the identity
at the reference momentum. -/
lemma exists_apply_eq_one (q : Vector 3) :
    ∃ L : StandardLorentzTransformation q, L q = 1 := by
  obtain ⟨L, hq, hL⟩ := exists_wignerElement_mem_comap_stabilizer q
  exact ⟨⟨L, fun p hp => (hL p hp).1⟩, hq⟩

/-- The Lorentz transformation of the standard transformation at a four-momentum `p` on the orbit
takes the reference momentum `q` to `p`. This is `smul_eq` stated in the Lorentz group. -/
lemma toLorentzGroup_smul_eq (L : StandardLorentzTransformation q) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) q) : toLorentzGroup (L p) • q = p := by
  rw [← coe_toRestrictedLorentzGroup, ← Subgroup.smul_def]
  exact L.smul_eq p hp

/-- The standard Lorentz transformation at a four-momentum `p` on the orbit carries Minkowski
products with the reference momentum `q` to Minkowski products with `p`. The product of `p` with
the transformed four-vector `toLorentzGroup (L p) • v` is the product of `q` with `v`. For example,
a polarization that satisfies the Lorenz condition at `q` is carried to one at `p`. -/
lemma minkowskiProduct_toLorentzGroup_smul (L : StandardLorentzTransformation q) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) q) (v : Vector 3) :
    ⟪p, toLorentzGroup (L p) • v⟫ₘ = ⟪q, v⟫ₘ := by
  rw [← Vector.minkowskiProduct_invariant q v (toLorentzGroup (L p)), L.toLorentzGroup_smul_eq hp]

/-- For a massive particle, the unit vector along a spatial axis, carried from rest to a
four-momentum on the mass shell by the standard Lorentz transformation there, satisfies the
Lorenz condition at that four-momentum. -/
lemma minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero {c : SpeedOfLight} {m : ℝ}
    (L : StandardLorentzTransformation (Vector.restMomentum c m : Vector 3)) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (Vector.restMomentum c m : Vector 3)) (i : Fin 3) :
    ⟪p, toLorentzGroup (L p) • Vector.basis (Sum.inr i)⟫ₘ = 0 := by
  rw [L.minkowskiProduct_toLorentzGroup_smul hp, Vector.minkowskiProduct_restMomentum_left,
    Vector.timeComponent_basis_sum_inr, mul_zero]

/-- Let the reference momentum `q` be a nonzero light-like four-vector, as for a photon. Let `v`
satisfy the Lorenz condition `⟪q, v⟫ₘ = 0` and have a nonzero Minkowski square. Let `p` be a
four-momentum on the orbit. Write `L p` for the standard Lorentz transformation at `p`, which
takes `q` to `p`. Write `ε` for the polarization `toLorentzGroup (L p) • v` at `p`. Then
some product `p μ * ε ν - p ν * ε μ` is nonzero. Up to the plane-wave factor, these products are
the components of the field strength of the plane wave with four-momentum `p` and polarization
`ε`. So `ε` is not a pure gauge mode at `p`
(`Lorentz.Vector.PolarizationSpace.mk_ne_zero_of_minkowskiProduct_self_ne_zero`). -/
lemma exists_apply_mul_toLorentzGroup_smul_ne (L : StandardLorentzTransformation q)
    (hq0 : q ≠ 0) (hq : ⟪q, q⟫ₘ = 0) {v : Vector 3} (hv : ⟪q, v⟫ₘ = 0) (hvv : ⟪v, v⟫ₘ ≠ 0)
    {p : Vector 3} (hp : p ∈ MulAction.orbit (restricted 3) q) :
    ∃ μ ν, p μ * (toLorentzGroup (L p) • v) ν ≠ p ν * (toLorentzGroup (L p) • v) μ := by
  have hε : ⟪p, toLorentzGroup (L p) • v⟫ₘ = 0 := by
    rw [L.minkowskiProduct_toLorentzGroup_smul hp, hv]
  have hp0 : p ≠ 0 := by
    rw [← L.toLorentzGroup_smul_eq hp]
    exact fun h => hq0 (MulAction.injective (toLorentzGroup (L p))
      (h.trans (Vector.smul_zero _).symm))
  by_contra! h
  exact Vector.PolarizationSpace.mk_ne_zero_of_minkowskiProduct_self_ne_zero
    (by rw [Vector.minkowskiProduct_self_eq_of_mem_orbit hp, hq]) hε
    (by rwa [Vector.minkowskiProduct_invariant])
    ((Vector.PolarizationSpace.mk_eq_zero_iff_forall_apply_mul_eq hp0 hε).mpr h)

/-!

## B. Wigner elements and changes of spin frame

-/

/-- With standard Lorentz transformations for the orbit of the reference momentum `q`, the
Wigner element of any Poincaré transformation at any four-momentum on the orbit is in the lifted
little group of `q`. -/
lemma wignerElement_mem_comap_stabilizer (L : StandardLorentzTransformation q) (g : ISL2C)
    {p : Vector 3} (hp : p ∈ MulAction.orbit (restricted 3) q) :
    wignerElement L g p ∈ (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup :=
  ISL2C.wignerElement_mem_comap_stabilizer L g q p (L.smul_eq p hp)
    (L.smul_eq _ (toRestrictedLorentzGroup g.lorentz •
      (⟨p, hp⟩ : MulAction.orbit (restricted 3) q)).2)

/-- Given standard Lorentz transformations `L` for the orbit of the reference momentum `q`, the new
standard Lorentz transformations `L p * R p` at each four-momentum `p`. Here `R p` is in the
lifted little group of `q` for every `p` on the orbit. First `R p` turns the spin frame at `q`,
then `L p` takes `q` to `p`. -/
def mulRight (L : StandardLorentzTransformation q) (R : Vector 3 → SL(2, ℂ))
    (hR : ∀ p ∈ MulAction.orbit (restricted 3) q,
      R p ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) :
    StandardLorentzTransformation q where
  toFun p := L p * R p
  smul_eq p hp := by
    rw [map_mul, mul_smul, MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp (hR p hp)),
      L.smul_eq p hp]

/-- After changing the spin frame by the little-group elements `R`, the standard Lorentz
transformation at the four-momentum `p` is the product `L p * R p`: first `R p` turns the spin
frame at `q`, then `L p` takes `q` to `p`. -/
@[simp]
lemma mulRight_apply (L : StandardLorentzTransformation q) (R : Vector 3 → SL(2, ℂ))
    (hR : ∀ p ∈ MulAction.orbit (restricted 3) q,
      R p ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
    (p : Vector 3) :
    L.mulRight R hR p = L p * R p := rfl

/-- How the Wigner element changes when the spin frame of the standard Lorentz transformations `L`
is changed by the little-group elements `R`. For the Poincaré transformation `g` at
the momentum `p`, it is `(R (momentumAction.smul g p))⁻¹ * wignerElement L g p * R p`. The factor
`R p` on the right is the frame change at the initial momentum `p`. The factor on the left undoes
the frame change at the final momentum `momentumAction.smul g p`. -/
lemma wignerElement_mulRight (L : StandardLorentzTransformation q) (R : Vector 3 → SL(2, ℂ))
    (hR : ∀ p ∈ MulAction.orbit (restricted 3) q,
      R p ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
    (g : ISL2C) (p : Vector 3) :
    wignerElement (L.mulRight R hR) g p =
      (R (momentumAction.smul g p))⁻¹ * wignerElement L g p * R p :=
  wignerElement_mul_right L R g p

/-!

## C. Comparing two choices of standard transformations

-/

/-- Let `L` and `L'` be two choices of standard Lorentz transformations for the orbit of the
reference momentum `q`. At a four-momentum `p` on the orbit, first apply `L' p`, which takes `q`
to `p`, then undo `L p`, which takes `p` back to `q`. The product `(L p)⁻¹ * L' p` therefore lies
in the lifted little group of `q`. -/
lemma inv_mul_mem_comap_stabilizer (L L' : StandardLorentzTransformation q) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) q) :
    (L p)⁻¹ * L' p ∈ (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, mul_smul, L'.smul_eq p hp,
    map_inv, inv_smul_eq_iff, L.smul_eq p hp]

/-- Any two choices of standard Lorentz transformations differ only by a change of spin frame.
Changing the spin frame of `L` at each four-momentum `p` by the little-group element
`(L p)⁻¹ * L' p` gives the second choice `L'`. -/
lemma mulRight_inv_mul (L L' : StandardLorentzTransformation q) :
    L.mulRight (fun p => (L p)⁻¹ * L' p) (fun _ hp => L.inv_mul_mem_comap_stabilizer L' hp) =
      L' := by
  ext p
  rw [mulRight_apply, mul_inv_cancel_left]

/-- How the Wigner element changes between two choices `L` and `L'` of standard Lorentz
transformations, for the Poincaré transformation `g` at the four-momentum `p`. Write `p'` for the
final momentum `momentumAction.smul g p`. Turning the spin frame at `p'` by `(L' p')⁻¹ * L p'`
after the Wigner element of `L` gives the same as turning the spin frame at `p` by
`(L' p)⁻¹ * L p` before the Wigner element of `L'`. -/
lemma inv_mul_mul_wignerElement (L L' : StandardLorentzTransformation q) (g : ISL2C)
    (p : Vector 3) :
    (L' (momentumAction.smul g p))⁻¹ * L (momentumAction.smul g p) * wignerElement L g p =
      wignerElement L' g p * ((L' p)⁻¹ * L p) := by
  have hW := L.wignerElement_mulRight (fun p => (L p)⁻¹ * L' p)
    (fun _ hp => L.inv_mul_mem_comap_stabilizer L' hp) g p
  rw [L.mulRight_inv_mul L'] at hW
  rw [hW]
  group

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Comparing a choice `L` of standard Lorentz transformations with itself at a four-momentum `p`
on the orbit gives the identity of the lifted little group. So a spin representation `D` of the
lifted little group leaves every spin vector unchanged. -/
lemma representation_inv_mul_self_apply (L : StandardLorentzTransformation q)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V)
    {p : Vector 3} (hp : p ∈ MulAction.orbit (restricted 3) q) (v : V) :
    D ⟨(L p)⁻¹ * L p, L.inv_mul_mem_comap_stabilizer L hp⟩ v = v := by
  simp only [inv_mul_cancel]
  exact LinearMap.congr_fun (map_one D) v

/-- The turns of the spin frame between three choices `L`, `L'` and `L''` of standard Lorentz
transformations compose, for a spin representation `D` of the lifted little group. At a
four-momentum `p` on the orbit, turning the spin from `L` to `L'` and then from `L'` to `L''` is
the same as turning it from `L` to `L''` directly. -/
lemma representation_inv_mul_apply_inv_mul_apply
    (L L' L'' : StandardLorentzTransformation q)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V)
    {p : Vector 3} (hp : p ∈ MulAction.orbit (restricted 3) q) (v : V) :
    D ⟨(L'' p)⁻¹ * L' p, L''.inv_mul_mem_comap_stabilizer L' hp⟩
        (D ⟨(L' p)⁻¹ * L p, L'.inv_mul_mem_comap_stabilizer L hp⟩ v) =
      D ⟨(L'' p)⁻¹ * L p, L''.inv_mul_mem_comap_stabilizer L hp⟩ v := by
  rw [← mul_apply_eq_comp, ← map_mul]
  congr 2
  ext1
  simp only [Subgroup.coe_mul]
  group

/-!

## D. Measurability on the orbit

-/

open MeasureTheory

/-- A family of lifted little-group elements over the orbit whose `SL(2, ℂ)` matrices depend
measurably on the four-momentum is almost everywhere strongly measurable, for any measure `μ` on
the orbit. The little group has the topology of its matrices. -/
private lemma aestronglyMeasurable_of_measurable_coe
    {R : MulAction.orbit (restricted 3) q →
      (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup}
    (hR : Measurable fun k => ((R k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
    (μ : Measure (MulAction.orbit (restricted 3) q)) : AEStronglyMeasurable R μ := by
  have he : Topology.IsEmbedding fun A : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup => ((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  have := he.isInducing.pseudoMetrizableSpace
  rw [← he.aestronglyMeasurable_comp_iff]
  exact hR.aestronglyMeasurable

/-- Suppose the matrices of the standard Lorentz transformations `L` depend measurably on the
four-momentum. Then the Wigner element of each Poincaré transformation `g`, as an element of the
lifted little group of the reference momentum, depends measurably on the momentum on the orbit.
Here measurable means almost everywhere strongly measurable for the measure `μ` on the orbit. -/
lemma aestronglyMeasurable_wignerElement (L : StandardLorentzTransformation q)
    (hL : Measurable fun p => (L p).1) (g : ISL2C)
    (μ : Measure (MulAction.orbit (restricted 3) q)) :
    AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q =>
      (⟨wignerElement L g k, L.wignerElement_mem_comap_stabilizer g k.2⟩ :
        (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)) μ :=
  aestronglyMeasurable_of_measurable_coe
    ((measurable_coe_wignerElement (L := L) hL g).comp measurable_subtypeVal) μ

/-- Suppose the matrices of two choices `L` and `L'` of standard Lorentz transformations depend
measurably on the four-momentum. Then so does the matrix of `(L p)⁻¹ * L' p`, the turn of the
spin frame between the two choices at the four-momentum `p`. -/
lemma measurable_coe_inv_mul (L L' : StandardLorentzTransformation q)
    (hL : Measurable fun p => (L p).1) (hL' : Measurable fun p => (L' p).1) :
    Measurable fun p => ((L p)⁻¹ * L' p).1 := by
  have hA : Measurable fun p => (L p).1.adjugate := continuous_id.matrix_adjugate.measurable.comp hL
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => hA.eval_matrix.mul hL'.eval_matrix

/-- Suppose the matrices of two choices `L` and `L'` of standard Lorentz transformations depend
measurably on the four-momentum. Then the turn of the spin frame between them, the lifted
little-group element `(L k)⁻¹ * L' k` at each momentum `k` of the orbit, depends measurably on `k`.
Here measurable means almost everywhere strongly measurable for the measure `μ` on the orbit. -/
lemma aestronglyMeasurable_inv_mul (L L' : StandardLorentzTransformation q)
    (hL : Measurable fun p => (L p).1) (hL' : Measurable fun p => (L' p).1)
    (μ : Measure (MulAction.orbit (restricted 3) q)) :
    AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q =>
      (⟨(L k)⁻¹ * L' k, L.inv_mul_mem_comap_stabilizer L' k.2⟩ :
        (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)) μ :=
  aestronglyMeasurable_of_measurable_coe
    ((L.measurable_coe_inv_mul L' hL hL').comp measurable_subtypeVal) μ

/-- Suppose the matrices of the standard Lorentz transformations `L` depend measurably on the
four-momentum. Then so do their Lorentz transformations `toLorentzGroup (L k)`, at the momenta `k`
of the orbit. Here measurable means almost everywhere strongly measurable for the measure `μ` on
the orbit. -/
lemma aestronglyMeasurable_toLorentzGroup (L : StandardLorentzTransformation q)
    (hL : Measurable fun p => (L p).1) (μ : Measure (MulAction.orbit (restricted 3) q)) :
    AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q => toLorentzGroup (L k)) μ := by
  have he : Topology.IsEmbedding fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding
  have := he.isInducing.pseudoMetrizableSpace
  have hA : AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q => L k) μ := by
    rw [← he.aestronglyMeasurable_comp_iff]
    exact (hL.comp measurable_subtypeVal).aestronglyMeasurable
  exact continuous_toLorentzGroup.comp_aestronglyMeasurable hA

/-!

## E. Continuity on the orbit

-/

open Filter Topology

/-- Suppose the matrices of the standard Lorentz transformations `L` depend continuously on the
four-momentum along the orbit at the four-momentum `k`. Then the Wigner element of the Lorentz
transformation with lift `A`, at the momentum `toRestrictedLorentzGroup A⁻¹ • k`, tends to the
identity as the `SL(2, ℂ)` matrix `A` tends to the identity. -/
lemma tendsto_wignerElement_ofSL2C (L : StandardLorentzTransformation q)
    (k : MulAction.orbit (restricted 3) q)
    (hk : ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k) :
    Tendsto (fun A : SL(2, ℂ) =>
      (⟨wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k),
        L.wignerElement_mem_comap_stabilizer (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k).2⟩ :
        (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)) (𝓝 1) (𝓝 1) := by
  have hs : Continuous fun A : SL(2, ℂ) => toRestrictedLorentzGroup A⁻¹ • k :=
    (continuous_toRestrictedLorentzGroup.comp continuous_inv).smul continuous_const
  have hm : ContinuousAt (fun A : SL(2, ℂ) =>
      (L ((toRestrictedLorentzGroup A⁻¹ • k : MulAction.orbit (restricted 3) q) : Vector 3)).1) 1 :=
    ContinuousAt.comp_of_eq (g := fun p : MulAction.orbit (restricted 3) q => (L p).1) hk
      hs.continuousAt (by simp)
  simp only [MulAction.orbit.coe_smul] at hm
  have h := (tendsto_const_nhds (x := ((L k)⁻¹ : SL(2, ℂ)).1)).mul
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.tendsto (1 : SL(2, ℂ)))
    |>.mul hm.tendsto
  rw [inv_one, map_one, one_smul, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul, mul_one, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one] at h
  refine tendsto_subtype_rng.2 (tendsto_subtype_rng.2 (h.congr fun A => ?_))
  have hW : wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • (k : Vector 3)) =
      (L k)⁻¹ * A * L (toRestrictedLorentzGroup A⁻¹ • (k : Vector 3)) := by
    rw [wignerElement_eq_iff, ← MulAction.orbit.coe_smul,
      momentumAction_smul_ofSL2C_toRestrictedLorentzGroup_inv_smul, lorentz_ofSL2C]
    group
  simp only [hW, Matrix.SpecialLinearGroup.coe_mul]

end StandardLorentzTransformation

end Lorentz.ISL2C
