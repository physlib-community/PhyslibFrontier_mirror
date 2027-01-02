/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# The polarization space of a vector field

## i. Overview

A plane wave of a vector field, such as the electromagnetic potential, has the form
`ε e^{-i ⟪k, x⟫ₘ / ℏ}`. Here `k` is its four-momentum and the four-vector `ε` its polarization.
Two conditions restrict the polarizations that describe physical states.

- The Lorenz condition `∂_μ A^μ = 0` becomes `⟪k, ε⟫ₘ = 0` for a plane wave.
- For a massless field such as the photon, the gauge transformation `A ↦ A + ∂ χ` changes the
  polarization by a multiple of the four-momentum, `ε ↦ ε + a k`. Polarizations which differ in
  this way describe the same state.

In this module we define the polarization space `Lorentz.Vector.PolarizationSpace k`. It is the
space of four-vectors `ε` with `⟪k, ε⟫ₘ = 0`, with two of them identified when they differ by a
multiple of `k`. The class of `ε` is `Lorentz.Vector.PolarizationSpace.mk k ε`. A linear map on
four-vectors which vanishes on `k` does not see gauge transformations. So it gives a linear map on
polarizations, `Lorentz.Vector.PolarizationSpace.lift`.

The definition covers both the massive and the massless case.
- If `⟪k, k⟫ₘ ≠ 0`, the four-momentum `k` does not satisfy its own Lorenz condition. So no two
  polarizations are identified. There are `d` polarizations, where `d` is the number of space
  dimensions. In `3 + 1` dimensions these are the three spin states of a massive vector particle.
- If `k` is a nonzero null vector, as for a photon, the gauge freedom removes one more direction.
  There are `d - 1` polarizations. In `3 + 1` dimensions these are the two transverse polarizations
  of the photon, which become its two helicity states `± 1`.

A pure gauge mode has no field strength. For a nonzero `k`, the class of `ε` is zero exactly when
all the products `k μ * ε ν - k ν * ε μ` vanish. Up to the plane-wave factor, these are the
components of the field strength of the wave. For a light-like `k`, a polarization with nonzero
Minkowski square is therefore never a pure gauge mode.

The little group of `k` acts on this space, by `Lorentz.Vector.PolarizationSpace.littleGroupRep`.
This gives the spin representation of a vector particle used in Wigner's construction.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace` : the polarizations satisfying the Lorenz condition, up to
  gauge transformations.
- `Lorentz.Vector.PolarizationSpace.lift` : a linear map on four-vectors vanishing on the
  four-momentum, as a linear map on polarizations.
- `Lorentz.Vector.PolarizationSpace.mk_eq_mk_iff` : two polarizations have the same class exactly
  when they differ by a gauge transformation.
- `Lorentz.Vector.PolarizationSpace.mk_eq_zero_iff_forall_apply_mul_eq` : a polarization is a pure
  gauge mode exactly when its plane wave has no field strength.
- `Lorentz.Vector.PolarizationSpace.mk_ne_zero_of_minkowskiProduct_self_ne_zero` : for a
  light-like four-momentum, a polarization with nonzero Minkowski square is not a pure gauge mode.
- `Lorentz.Vector.PolarizationSpace.finrank_of_minkowskiProduct_self_ne_zero` : for a massive
  four-momentum there are `d` polarizations.
- `Lorentz.Vector.PolarizationSpace.finrank_of_minkowskiProduct_self_eq_zero` : for a nonzero null
  four-momentum there are `d - 1` polarizations.

## iii. Table of contents

- A. The polarization space
- B. Gauge transformations
- C. The number of polarizations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.2, for the transversality condition of massive fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. The "little group" of a reference momentum is introduced
  there. Its representation fixes that of the Poincaré group up to equivalence.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The polarization space

-/

/-- The polarization space of a vector field with four-momentum `k`. Its elements are the
four-vectors `ε` satisfying the Lorenz condition `⟪k, ε⟫ₘ = 0`, with two of them identified when
they differ by a multiple of `k`, a gauge transformation. -/
def PolarizationSpace (k : Vector d) : Type :=
  LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ) ⧸
    (ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype

namespace PolarizationSpace

variable {k : Vector d}

/-- Polarizations can be added, as the four-vectors representing them can. -/
noncomputable instance : AddCommGroup (PolarizationSpace k) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ) ⧸
    (ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype))

/-- Polarizations can be multiplied by real numbers, as the four-vectors representing them can. -/
noncomputable instance : Module ℝ (PolarizationSpace k) :=
  inferInstanceAs (Module ℝ (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ) ⧸
    (ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype))

/-- The class of a polarization `ε` satisfying the Lorenz condition `⟪k, ε⟫ₘ = 0`. -/
noncomputable def mk (k : Vector d) (ε : Vector d) (hε : ⟪k, ε⟫ₘ = 0) : PolarizationSpace k :=
  Submodule.Quotient.mk
    (p := (ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype)
    ⟨ε, LinearMap.mem_ker.mpr hε⟩

/-- Every element of the polarization space is the class of a polarization satisfying the Lorenz
condition. -/
lemma exists_mk_eq (x : PolarizationSpace k) :
    ∃ ε : Vector d, ∃ hε : ⟪k, ε⟫ₘ = 0, mk k ε hε = x := by
  obtain ⟨⟨ε, hε⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨ε, LinearMap.mem_ker.mp hε, rfl⟩

/-- Equal polarizations have equal classes. -/
lemma mk_congr {ε ε' : Vector d} (hε : ⟪k, ε⟫ₘ = 0) (hε' : ⟪k, ε'⟫ₘ = 0) (h : ε = ε') :
    mk k ε hε = mk k ε' hε' := by
  subst h
  rfl

/-- The class of a sum of polarizations is the sum of their classes. -/
lemma mk_add {ε ε' : Vector d} (hε : ⟪k, ε⟫ₘ = 0) (hε' : ⟪k, ε'⟫ₘ = 0)
    (h : ⟪k, ε + ε'⟫ₘ = 0) : mk k (ε + ε') h = mk k ε hε + mk k ε' hε' := rfl

/-- The class of a multiple of a polarization is the multiple of its class. -/
lemma mk_smul (a : ℝ) {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0) (h : ⟪k, a • ε⟫ₘ = 0) :
    mk k (a • ε) h = a • mk k ε hε := rfl

/-- The class of a real linear combination of polarizations is the same combination of their
classes. -/
lemma mk_sum_smul {ι : Type} [Fintype ι] (r : ι → ℝ) (ε : ι → Vector d)
    (hε : ∀ i, ⟪k, ε i⟫ₘ = 0) (h : ⟪k, ∑ i, r i • ε i⟫ₘ = 0) :
    mk k (∑ i, r i • ε i) h = ∑ i, r i • mk k (ε i) (hε i) := by
  have e : (⟨∑ i, r i • ε i, LinearMap.mem_ker.mpr h⟩ :
      LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)) =
      ∑ i, r i • ⟨ε i, LinearMap.mem_ker.mpr (hε i)⟩ := Subtype.ext (by simp)
  exact (congrArg (Submodule.mkQ _) e).trans (by simp only [map_sum, map_smul]; rfl)

/-- A linear map on four-vectors which vanishes on the four-momentum `k` does not see gauge
transformations. So it gives a linear map on the polarizations. -/
noncomputable def lift {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Vector d →ₗ[ℝ] M)
    (hf : f k = 0) : PolarizationSpace k →ₗ[ℝ] M :=
  Submodule.liftQ _ (f ∘ₗ (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype)
    fun ε hε => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hε
      rw [Submodule.subtype_apply] at ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← ha, map_smul, hf,
        _root_.smul_zero]

/-- The linear map on polarizations given by a linear map `f` on four-vectors sends the class of
a polarization `ε` to `f ε`. -/
@[simp]
lemma lift_mk {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Vector d →ₗ[ℝ] M) (hf : f k = 0)
    {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0) : lift f hf (mk k ε hε) = f ε := rfl

/-!

## B. Gauge transformations

-/

/-- Two polarizations have the same class exactly when they differ by a multiple of the
four-momentum, that is, by a gauge transformation. -/
lemma mk_eq_mk_iff {ε ε' : Vector d} (hε : ⟪k, ε⟫ₘ = 0) (hε' : ⟪k, ε'⟫ₘ = 0) :
    mk k ε' hε' = mk k ε hε ↔ ∃ a : ℝ, ε' = ε + a • k := by
  refine (Submodule.Quotient.eq _).trans ?_
  rw [Submodule.mem_comap, Submodule.mem_span_singleton]
  simp only [Submodule.subtype_apply, AddSubgroupClass.coe_sub]
  exact exists_congr fun a => ⟨fun h => by rw [h, add_sub_cancel], fun h => by
    rw [h, add_sub_cancel_left]⟩

/-- A polarization has class zero exactly when it is a multiple of the four-momentum, a pure gauge
mode. -/
lemma mk_eq_zero_iff {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0) :
    mk k ε hε = 0 ↔ ∃ a : ℝ, ε = a • k := by
  have h0 : ⟪k, (0 : Vector d)⟫ₘ = 0 := map_zero _
  have : (0 : PolarizationSpace k) = mk k 0 h0 := rfl
  rw [this, mk_eq_mk_iff h0 hε]
  simp

/-- For a nonzero four-momentum `k`, a polarization `ε` is a pure gauge mode exactly when all the
products `k μ * ε ν - k ν * ε μ` vanish. Up to the plane-wave factor, these products are the
components of the field strength of a plane wave with four-momentum `k` and polarization `ε`. So a
polarization is a pure gauge mode exactly when its plane wave has no field strength. -/
lemma mk_eq_zero_iff_forall_apply_mul_eq (hk : k ≠ 0) {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0) :
    mk k ε hε = 0 ↔ ∀ μ ν, k μ * ε ν = k ν * ε μ := by
  rw [mk_eq_zero_iff]
  refine ⟨fun ⟨a, ha⟩ μ ν => by rw [ha, apply_smul, apply_smul]; ring, fun h => ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, k μ ≠ 0 := by
    by_contra! h0
    exact hk (ext_of_apply fun μ => by rw [h0 μ, zero_apply])
  refine ⟨ε μ / k μ, ext_of_apply fun ν => ?_⟩
  rw [apply_smul, div_mul_eq_mul_div, eq_div_iff hμ, mul_comm, h μ ν, mul_comm]

/-- For a light-like four-momentum `k`, a polarization `ε` with `⟪ε, ε⟫ₘ ≠ 0` is not a pure gauge
mode. A multiple of `k` has Minkowski square zero. For example, a nonzero spacelike
polarization transverse to the motion of a photon has negative square, so it describes a physical
state. -/
lemma mk_ne_zero_of_minkowskiProduct_self_ne_zero (hk : ⟪k, k⟫ₘ = 0) {ε : Vector d}
    (hε : ⟪k, ε⟫ₘ = 0) (hεε : ⟪ε, ε⟫ₘ ≠ 0) : mk k ε hε ≠ 0 := by
  rw [Ne, mk_eq_zero_iff]
  rintro ⟨a, rfl⟩
  exact hεε (by rw [minkowskiProduct_smul_self, hk, mul_zero])

/-- A gauge transformation does not change the class of a polarization. -/
lemma mk_add_smul (a : ℝ) {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0)
    (h : ⟪k, ε + a • k⟫ₘ = 0) : mk k (ε + a • k) h = mk k ε hε :=
  (mk_eq_mk_iff hε h).mpr ⟨a, rfl⟩

/-!

## C. The number of polarizations

-/

/-- The four-vectors satisfying the Lorenz condition for a nonzero four-momentum form a space of
dimension `d`, one less than spacetime. -/
private lemma finrank_ker_minkowskiProduct (hk : k ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)) = d := by
  have hf : (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ) ≠ 0 := fun h =>
    hk ((minkowskiProduct_eq_zero_forall_iff k).mp fun q => LinearMap.congr_fun h q)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  simp only [Module.finrank_eq_card_basis basis, Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- For a four-momentum with `⟪k, k⟫ₘ ≠ 0`, such as that of a massive particle, there are `d`
polarizations, one for each space dimension. In `3 + 1` dimensions these are the three spin states
of a massive vector particle. -/
lemma finrank_of_minkowskiProduct_self_ne_zero (hk : ⟪k, k⟫ₘ ≠ 0) :
    Module.finrank ℝ (PolarizationSpace k) = d := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hbot : (ℝ ∙ k).comap
      (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨ε, hε⟩ h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    have ha : a * ⟪k, k⟫ₘ = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      exact LinearMap.mem_ker.mp hε
    simp [(mul_eq_zero.mp ha).resolve_right hk]
  have h := Submodule.finrank_quotient_add_finrank
    ((ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)).subtype)
  rw [congrArg (fun N : Submodule ℝ _ => Module.finrank ℝ N) hbot, finrank_bot, add_zero,
    finrank_ker_minkowskiProduct hk0] at h
  exact h

/-- For a nonzero null four-momentum, such as that of a photon, there are `d - 1` polarizations:
the gauge freedom removes one. In `3 + 1` dimensions these are the two transverse polarizations
of the photon. -/
lemma finrank_of_minkowskiProduct_self_eq_zero (hk0 : k ≠ 0) (hk : ⟪k, k⟫ₘ = 0) :
    Module.finrank ℝ (PolarizationSpace k) = d - 1 := by
  set K := LinearMap.ker (minkowskiProduct k : Vector d →ₗ[ℝ] ℝ)
  have hspan : (ℝ ∙ k).comap K.subtype = ℝ ∙ (⟨k, LinearMap.mem_ker.mpr hk⟩ : K) := by
    ext ⟨ε, hε⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_span_singleton,
      Subtype.ext_iff, SetLike.val_smul]
  have h := Submodule.finrank_quotient_add_finrank ((ℝ ∙ k).comap K.subtype)
  rw [congrArg (fun N : Submodule ℝ K => Module.finrank ℝ N) hspan,
    finrank_span_singleton (by simpa [Subtype.ext_iff] using hk0),
    finrank_ker_minkowskiProduct hk0] at h
  exact Nat.eq_sub_of_add_eq h

end PolarizationSpace

end Vector

end Lorentz
