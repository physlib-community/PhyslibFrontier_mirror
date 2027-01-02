/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Transport
/-!

# The Minkowski product of polarizations

## i. Overview

A one-particle state of a vector particle, such as the photon or a massive spin-one boson, has a
polarization at each four-momentum `k`. To build the Hilbert space of such states we need the
length of a polarization. The natural candidate is the Minkowski product of the polarization
vectors. It is unchanged by Lorentz transformations. It must also be well defined on the
polarizations, the elements of `Lorentz.Vector.PolarizationSpace k`. These are the four-vectors
`ε` with `⟪k, ε⟫ₘ = 0`, the Lorenz condition, up to adding a multiple of `k`, a gauge
transformation.

In this module we define the Minkowski product of two polarizations,
`Lorentz.Vector.PolarizationSpace.minkowskiForm k`. It is the Minkowski product of any two
four-vectors representing them. It does not depend on the representatives. The reason is that a
gauge mode, a multiple of `k`, is orthogonal to every four-vector satisfying the Lorenz
condition.

A Lorentz transformation taking `k` to `p` carries the Minkowski product of polarizations at `k`
to that at `p`. So the little group of `k` acts on the polarizations by isometries.

The four-vectors satisfying the Lorenz condition at a massive or massless four-momentum are
spacelike or lightlike. The lightlike ones are exactly the gauge modes. So minus the Minkowski
product is positive definite on the polarizations at every nonzero four-momentum `k` that is not
spacelike. This is why the photon has positive-norm states only after the gauge modes are
removed. Minus the Minkowski product is the inner product used for the one-particle states of
vector particles.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.minkowskiForm` : the Minkowski product of polarizations.
- `Lorentz.Vector.PolarizationSpace.minkowskiForm_mk` : it is the Minkowski product of the
  four-vectors representing the polarizations.
- `Lorentz.Vector.PolarizationSpace.isSymm_minkowskiForm` : it is symmetric.
- `Lorentz.Vector.PolarizationSpace.minkowskiForm_transport` : Lorentz transformations preserve it.
- `Lorentz.Vector.PolarizationSpace.minkowskiForm_littleGroupRep` : the little group acts by
  isometries.
- `Lorentz.Vector.PolarizationSpace.minkowskiForm_self_nonpos` : for a nonzero four-momentum that
  is not spacelike, the Minkowski square of a polarization is never positive.
- `Lorentz.Vector.PolarizationSpace.minkowskiForm_self_eq_zero_iff` : it vanishes only for the
  zero polarization.
- `Lorentz.Vector.PolarizationSpace.minkowskiForm_self_neg` : every nonzero polarization has
  negative Minkowski square.
- `Lorentz.Vector.PolarizationSpace.eq_zero_of_forall_minkowskiForm_eq_zero` : only the zero
  polarization is orthogonal to all polarizations.

## iii. Table of contents

- A. The Minkowski product of polarizations
- B. Lorentz transformations
- C. Minus the Minkowski product is positive definite

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Gupta–Bleuler formalism, section Overview, for the zero-norm states
  being the gauge modes and the positive definite form once they are removed.
  <https://en.wikipedia.org/wiki/Gupta%E2%80%93Bleuler_formalism#Overview>.
  [ref: wikipedia_gupta_bleuler]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C

variable {d : ℕ} {k p : Vector d}

/-!

## A. The Minkowski product of polarizations

-/

/-- The Minkowski product of two polarizations of a vector field with four-momentum `k`. It is the
Minkowski product of any two four-vectors satisfying the Lorenz condition that represent them. -/
noncomputable def minkowskiForm (k : Vector d) : LinearMap.BilinForm ℝ (PolarizationSpace k) :=
  (Submodule.liftQ _ (Submodule.liftQ _
    (LinearMap.mk₂ ℝ (fun ε η : LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ) =>
      ⟪(ε : Vector d), (η : Vector d)⟫ₘ)
      (fun ε ε' η => by simp only [Submodule.coe_add, ContinuousLinearMap.map_add₂])
      (fun a ε η => by simp only [Submodule.coe_smul, ContinuousLinearMap.map_smul₂,
        smul_eq_mul])
      (fun ε η η' => by simp only [Submodule.coe_add, map_add])
      (fun a ε η => by simp only [Submodule.coe_smul, map_smul, smul_eq_mul])) fun ε hε =>
        LinearMap.mem_ker.mpr (LinearMap.ext fun η =>
          minkowskiProduct_eq_zero_of_mem_span_of_minkowskiProduct_eq_zero hε
            (LinearMap.mem_ker.mp η.2))).flip
    fun η hη => LinearMap.mem_ker.mpr (LinearMap.ext fun x => by
      obtain ⟨ε, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (minkowskiProduct_symm _ _).trans
        (minkowskiProduct_eq_zero_of_mem_span_of_minkowskiProduct_eq_zero hη
          (LinearMap.mem_ker.mp ε.2)))).flip

/-- The Minkowski product of the polarizations represented by the four-vectors `ε` and `ε'` is
their Minkowski product. -/
@[simp]
lemma minkowskiForm_mk {ε ε' : Vector d} (hε : ⟪k, ε⟫ₘ = 0) (hε' : ⟪k, ε'⟫ₘ = 0) :
    minkowskiForm k (mk k ε hε) (mk k ε' hε') = ⟪ε, ε'⟫ₘ := by
  rfl

/-- The Minkowski product of polarizations is symmetric. -/
lemma minkowskiForm_comm (x y : PolarizationSpace k) :
    minkowskiForm k x y = minkowskiForm k y x := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  obtain ⟨ε', hε', rfl⟩ := exists_mk_eq y
  rw [minkowskiForm_mk, minkowskiForm_mk, minkowskiProduct_symm]

/-- The Minkowski product of polarizations is a symmetric bilinear form. -/
lemma isSymm_minkowskiForm : (minkowskiForm k).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr minkowskiForm_comm

/-!

## B. Lorentz transformations

-/

/-- A Lorentz transformation taking the four-momentum `k` to `p` carries the Minkowski product of
two polarizations at `k` to the Minkowski product of the transported polarizations at `p`. -/
@[simp]
lemma minkowskiForm_transport {Λ : LorentzGroup d} (h : Λ • k = p)
    (x y : PolarizationSpace k) :
    minkowskiForm p (transport h x) (transport h y) = minkowskiForm k x y := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  obtain ⟨ε', hε', rfl⟩ := exists_mk_eq y
  rw [transport_mk, transport_mk, minkowskiForm_mk, minkowskiForm_mk, minkowskiProduct_invariant]

/-- The little group of a four-momentum acts on its polarizations by isometries of their Minkowski
product. -/
@[simp]
lemma minkowskiForm_littleGroupRep {v : Vector 3}
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) v).comap toRestrictedLorentzGroup)
    (x y : PolarizationSpace v) :
    minkowskiForm v (littleGroupRep v B x) (littleGroupRep v B y) = minkowskiForm v x y := by
  rw [← transport_eq_littleGroupRep, minkowskiForm_transport]

/-!

## C. Minus the Minkowski product is positive definite

-/

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, no
polarization has positive Minkowski square. -/
lemma minkowskiForm_self_nonpos (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ) (x : PolarizationSpace k) :
    minkowskiForm k x x ≤ 0 := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [minkowskiForm_mk]
  exact minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero hk0 hk hε

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, only
the zero polarization has Minkowski square zero. -/
lemma minkowskiForm_self_eq_zero_iff (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ)
    (x : PolarizationSpace k) : minkowskiForm k x x = 0 ↔ x = 0 := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  rw [minkowskiForm_mk, minkowskiProduct_self_eq_zero_iff_of_minkowskiProduct_eq_zero hk0 hk hε,
    mk_eq_zero_iff]

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle,
every nonzero polarization has negative Minkowski square. -/
lemma minkowskiForm_self_neg (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ) {x : PolarizationSpace k}
    (hx : x ≠ 0) : minkowskiForm k x x < 0 :=
  (minkowskiForm_self_nonpos hk0 hk x).lt_of_ne fun h =>
    hx ((minkowskiForm_self_eq_zero_iff hk0 hk x).mp h)

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, only
the zero polarization is orthogonal to every polarization in the Minkowski product. -/
lemma eq_zero_of_forall_minkowskiForm_eq_zero (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ)
    {x : PolarizationSpace k} (h : ∀ y, minkowskiForm k x y = 0) : x = 0 :=
  (minkowskiForm_self_eq_zero_iff hk0 hk x).mp (h x)

end Lorentz.Vector.PolarizationSpace
