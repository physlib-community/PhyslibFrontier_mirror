/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.WignerElement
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
the Lorenz condition at `q` to polarizations satisfying it at `p`. With it, the
Wigner element of any transformation at any momentum on the orbit is in the lifted little group
of `q`. Multiplying the choice on the right by little-group elements gives another choice, which
changes the spin frame at each momentum.

## ii. Key results

- `Lorentz.ISL2C.StandardLorentzTransformation` : a choice of lifted standard Lorentz
  transformations for the orbit of a reference momentum.
- `Lorentz.ISL2C.StandardLorentzTransformation.exists_apply_eq_one` : a choice exists that is
  the identity at the reference momentum.
- `Lorentz.ISL2C.StandardLorentzTransformation.minkowskiProduct_toLorentzGroup_smul` : Minkowski
  products with the reference momentum are carried to Minkowski products with each momentum.
- `Lorentz.ISL2C.StandardLorentzTransformation.wignerElement_mem_comap_stabilizer` : the Wigner
  elements lie in the lifted little group.
- `Lorentz.ISL2C.StandardLorentzTransformation.mulRight` : changing the spin frame at each
  momentum by a little-group element.

## iii. Table of contents

- A. The standard Lorentz transformations
- B. Wigner elements and changes of spin frame

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (10), the standard Lorentz transformations.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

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

end StandardLorentzTransformation

end Lorentz.ISL2C
