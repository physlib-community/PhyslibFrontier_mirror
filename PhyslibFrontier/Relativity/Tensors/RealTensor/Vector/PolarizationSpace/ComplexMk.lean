/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Transport
/-!

# The class of a complex polarization vector

## i. Overview

A plane wave of a complex vector field, such as the photon field or the Proca field of a massive
spin-one particle, has a complex polarization vector `v` at its four-momentum `k`. Its component
`v μ` along each spacetime index `μ` is a complex number. The Lorenz condition `∂_μ A^μ = 0`
becomes `∑ μ, minkowskiMatrix μ μ * k μ * v μ = 0`. Adding a complex multiple of `k` to `v` is a
gauge transformation. For a photon it does not change the state.

The complex polarizations at `k` are the elements of `ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace k`.
They are the complex combinations of real polarization classes. In this module we define the class
`Lorentz.Vector.PolarizationSpace.complexMk k v hv` of the complex polarization vector `v` up to
gauge transformations. It is the class of its real part plus the imaginary unit times the class of
its imaginary part.

The class is complex-linear in the polarization vector. It vanishes exactly when the polarization
vector is a complex multiple of `k`, a pure gauge mode. For a four-momentum with nonzero Minkowski
square, as for a massive particle, only the zero vector has class zero. Every complex polarization
is the class of some polarization vector. A Lorentz transformation acts on the class by acting on
the components of the polarization vector. In particular the lifted little group of `k` acts on
the classes at `k` in this way.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.complexMk` : the class of a complex polarization vector.
- `Lorentz.Vector.PolarizationSpace.complexMk_sum_mul_ofReal` : the class of a complex combination
  of real polarization vectors.
- `Lorentz.Vector.PolarizationSpace.complexMk_add` and
  `Lorentz.Vector.PolarizationSpace.complexMk_smul` : the class is complex-linear.
- `Lorentz.Vector.PolarizationSpace.complexMk_eq_zero_iff` : a polarization vector has class zero
  exactly when it is a pure gauge mode.
- `Lorentz.Vector.PolarizationSpace.complexMk_eq_complexMk_iff` : two polarization vectors have the
  same class exactly when they differ by a gauge transformation.
- `Lorentz.Vector.PolarizationSpace.complexMk_eq_zero_iff_of_minkowskiProduct_self_ne_zero` : for
  a four-momentum with nonzero Minkowski square only the zero polarization vector has class zero.
- `Lorentz.Vector.PolarizationSpace.exists_complexMk_eq` : every complex polarization is the class
  of a polarization vector.
- `Lorentz.Vector.PolarizationSpace.baseChange_transport_complexMk` : a Lorentz transformation acts
  on the class through the components of the polarization vector.
- `Lorentz.Vector.PolarizationSpace.complexLittleGroupRep_complexMk` : the lifted little group
  acts on the class through the components of the polarization vector.

## iii. Table of contents

- A. The class of a complex polarization vector
- B. Gauge transformations
- C. Lorentz transformations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Gauge fixing, section Gauge freedom, for the gauge transformations of
  the electromagnetic potential. <https://en.wikipedia.org/wiki/Gauge_fixing#Gauge_freedom>.
  [ref: wikipedia_gauge_fixing]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open TensorProduct

variable {d : ℕ} {k p : Vector d}

/-!

## A. The class of a complex polarization vector

-/

/-- The gauge equivalence class of the complex polarization vector `v` at the four-momentum `k`,
where adding a multiple of `k` is ignored. The component `v μ` along each spacetime index `μ` is a
complex number, and `v` satisfies the Lorenz condition. The class is the class of its real part
plus the imaginary unit times the class of its imaginary part. -/
noncomputable def complexMk (k : Vector d) (v : Fin 1 ⊕ Fin d → ℂ)
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) : ℂ ⊗[ℝ] PolarizationSpace k :=
  (1 : ℂ) ⊗ₜ[ℝ] mk k ⟨fun μ => (v μ).re⟩ (minkowskiProduct_re_eq_zero hv) +
    Complex.I ⊗ₜ[ℝ] mk k ⟨fun μ => (v μ).im⟩ (minkowskiProduct_im_eq_zero hv)

/-- The gauge equivalence class of a complex polarization vector is the class of its real part
plus the imaginary unit times the class of its imaginary part. -/
lemma complexMk_eq (v : Fin 1 ⊕ Fin d → ℂ)
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) :
    complexMk k v hv =
      (1 : ℂ) ⊗ₜ[ℝ] mk k ⟨fun μ => (v μ).re⟩ (minkowskiProduct_re_eq_zero hv) +
        Complex.I ⊗ₜ[ℝ] mk k ⟨fun μ => (v μ).im⟩ (minkowskiProduct_im_eq_zero hv) := rfl

/-- Equal complex polarization vectors have equal gauge equivalence classes. -/
lemma complexMk_congr {v w : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (hw : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * w μ = 0) (h : v = w) :
    complexMk k v hv = complexMk k w hw := by
  subst h
  rfl

/-- The gauge equivalence class of a complex combination of real polarization vectors is the same
combination of their classes. -/
lemma complexMk_sum_mul_ofReal {ι : Type} [Fintype ι] (a : ι → ℂ) (ε : ι → Vector d)
    (hε : ∀ i, ⟪k, ε i⟫ₘ = 0)
    (h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * ∑ i, a i * (ε i μ : ℂ) = 0) :
    complexMk k (fun μ => ∑ i, a i * (ε i μ : ℂ)) h = ∑ i, a i ⊗ₜ[ℝ] mk k (ε i) (hε i) := by
  have hs (r : ι → ℝ) : ⟪k, ∑ i, r i • ε i⟫ₘ = 0 := by
    simp [map_sum, hε]
  rw [complexMk_eq, mk_congr (ε := ⟨fun μ => (∑ i, a i * (ε i μ : ℂ)).re⟩) _
      (hs fun i => (a i).re) (ext_of_apply fun μ => by simp [apply_sum, Complex.re_sum]),
    mk_congr (ε := ⟨fun μ => (∑ i, a i * (ε i μ : ℂ)).im⟩) _
      (hs fun i => (a i).im) (ext_of_apply fun μ => by simp [apply_sum, Complex.im_sum]),
    mk_sum_smul _ _ hε, mk_sum_smul _ _ hε, tmul_sum, tmul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_tmul, ← smul_tmul, ← add_tmul, Complex.real_smul, Complex.real_smul, mul_one,
    Complex.re_add_im]

/-- The gauge equivalence class of a complex multiple `a` of a real polarization vector is `a`
times its class. -/
lemma complexMk_mul_ofReal (a : ℂ) {ε : Vector d} (hε : ⟪k, ε⟫ₘ = 0)
    (h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (a * (ε μ : ℂ)) = 0) :
    complexMk k (fun μ => a * (ε μ : ℂ)) h = a ⊗ₜ[ℝ] mk k ε hε := by
  have h' := complexMk_sum_mul_ofReal (fun _ : Unit => a) (fun _ => ε) (fun _ => hε)
    (by simpa using h)
  simpa using h'

/-- The zero polarization vector has gauge equivalence class zero. -/
lemma complexMk_zero
    (h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (0 : Fin 1 ⊕ Fin d → ℂ) μ = 0) :
    complexMk k 0 h = 0 := by
  have h0 : mk k 0 (map_zero _) = 0 := rfl
  rw [complexMk_eq, mk_congr (ε := ⟨fun μ => ((0 : Fin 1 ⊕ Fin d → ℂ) μ).re⟩) _ (map_zero _)
      (ext_of_apply fun μ => by simp [Lorentz.Vector.zero_apply]),
    mk_congr (ε := ⟨fun μ => ((0 : Fin 1 ⊕ Fin d → ℂ) μ).im⟩) _ (map_zero _)
      (ext_of_apply fun μ => by simp [Lorentz.Vector.zero_apply]), h0, tmul_zero, tmul_zero,
    add_zero]

/-- The gauge equivalence class of the sum of two complex polarization vectors is the sum of their
classes. -/
lemma complexMk_add {v w : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (hw : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * w μ = 0)
    (h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (v + w) μ = 0) :
    complexMk k (v + w) h = complexMk k v hv + complexMk k w hw := by
  rw [complexMk_eq, complexMk_eq, complexMk_eq,
    mk_congr (ε := ⟨fun μ => ((v + w) μ).re⟩)
      (ε' := ⟨fun μ => (v μ).re⟩ + ⟨fun μ => (w μ).re⟩) _
      (by rw [map_add, minkowskiProduct_re_eq_zero hv, minkowskiProduct_re_eq_zero hw, add_zero])
      (ext_of_apply fun μ => by simp [apply_add]),
    mk_add (minkowskiProduct_re_eq_zero hv) (minkowskiProduct_re_eq_zero hw),
    mk_congr (ε := ⟨fun μ => ((v + w) μ).im⟩)
      (ε' := ⟨fun μ => (v μ).im⟩ + ⟨fun μ => (w μ).im⟩) _
      (by rw [map_add, minkowskiProduct_im_eq_zero hv, minkowskiProduct_im_eq_zero hw, add_zero])
      (ext_of_apply fun μ => by simp [apply_add]),
    mk_add (minkowskiProduct_im_eq_zero hv) (minkowskiProduct_im_eq_zero hw), tmul_add,
    tmul_add]
  abel

/-- The gauge equivalence class of a complex multiple `a` of a complex polarization vector is `a`
times its class. -/
lemma complexMk_smul (a : ℂ) {v : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (a • v) μ = 0) :
    complexMk k (a • v) h = a • complexMk k v hv := by
  have hr := minkowskiProduct_re_eq_zero hv
  have hi := minkowskiProduct_im_eq_zero hv
  have key (z : ℂ) (x : PolarizationSpace k) : z ⊗ₜ[ℝ] x = z • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  have key' (r : ℝ) (x : PolarizationSpace k) :
      (1 : ℂ) ⊗ₜ[ℝ] (r • x) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    rw [← smul_tmul, Complex.real_smul, ← smul_eq_mul, ← smul_tmul']
  rw [complexMk_eq, complexMk_eq,
    mk_congr (ε := ⟨fun μ => ((a • v) μ).re⟩) (ε' := a.re • ⟨fun μ => (v μ).re⟩ +
        (-a.im) • ⟨fun μ => (v μ).im⟩) _
      (by rw [map_add, map_smul, map_smul, hr, hi, _root_.smul_zero, _root_.smul_zero, add_zero])
      (ext_of_apply fun μ => by simp [apply_add, apply_smul]; ring),
    mk_add (by rw [map_smul, hr, _root_.smul_zero]) (by rw [map_smul, hi, _root_.smul_zero]),
    mk_smul a.re hr, mk_smul (-a.im) hi,
    mk_congr (ε := ⟨fun μ => ((a • v) μ).im⟩) (ε' := a.re • ⟨fun μ => (v μ).im⟩ +
        a.im • ⟨fun μ => (v μ).re⟩) _
      (by rw [map_add, map_smul, map_smul, hr, hi, _root_.smul_zero, _root_.smul_zero, add_zero])
      (ext_of_apply fun μ => by simp [apply_add, apply_smul]),
    mk_add (by rw [map_smul, hi, _root_.smul_zero]) (by rw [map_smul, hr, _root_.smul_zero]),
    mk_smul a.re hi, mk_smul a.im hr]
  simp only [tmul_add, key Complex.I, key']
  conv_rhs => rw [← Complex.re_add_im a]
  match_scalars
  · ring
  · linear_combination -(a.im : ℂ) * Complex.I_sq

/-- The gauge equivalence class of the difference of two complex polarization vectors is the
difference of their classes. -/
lemma complexMk_sub {v w : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (hw : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * w μ = 0)
    (h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (v - w) μ = 0) :
    complexMk k (v - w) h = complexMk k v hv - complexMk k w hw := by
  have hw' : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * ((-1 : ℂ) • w) μ = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, Finset.sum_neg_distrib, hw,
      neg_zero]
  have hvw : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (v + (-1 : ℂ) • w) μ = 0 := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hw', zero_add]
  rw [complexMk_congr h hvw (by rw [neg_one_smul, sub_eq_add_neg]), complexMk_add hv hw' hvw,
    complexMk_smul _ hw hw', neg_one_smul, sub_eq_add_neg]

/-!

## B. Gauge transformations

-/

/-- A complex polarization vector has gauge equivalence class zero exactly when it is a complex
multiple of the four-momentum, a pure gauge mode. -/
lemma complexMk_eq_zero_iff {v : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) :
    complexMk k v hv = 0 ↔ ∃ a : ℂ, v = fun μ => a * (k μ : ℂ) := by
  constructor
  · intro h0
    have hre : mk k ⟨fun μ => (v μ).re⟩ (minkowskiProduct_re_eq_zero hv) = 0 := by
      simpa [complexMk_eq] using congrArg (fun x => TensorProduct.lid ℝ (PolarizationSpace k)
        (Complex.reLm.rTensor (PolarizationSpace k) x)) h0
    have him : mk k ⟨fun μ => (v μ).im⟩ (minkowskiProduct_im_eq_zero hv) = 0 := by
      simpa [complexMk_eq] using congrArg (fun x => TensorProduct.lid ℝ (PolarizationSpace k)
        (Complex.imLm.rTensor (PolarizationSpace k) x)) h0
    obtain ⟨a, ha⟩ := (mk_eq_zero_iff _).mp hre
    obtain ⟨b, hb⟩ := (mk_eq_zero_iff _).mp him
    refine ⟨a + b * Complex.I, funext fun μ => Complex.ext ?_ ?_⟩
    · have e := congrArg (fun x : Vector d => x μ) ha
      simp only [apply_smul] at e
      simp [e]
    · have e := congrArg (fun x : Vector d => x μ) hb
      simp only [apply_smul] at e
      simp [e]
  · rintro ⟨a, rfl⟩
    by_cases ha : a = 0
    · subst ha
      rw [complexMk_congr (w := 0) hv (by simp) (funext fun μ => zero_mul _), complexMk_zero]
    · have hk : ⟪k, k⟫ₘ = 0 := by
        rw [sum_minkowskiMatrix_mul_mul_ofReal] at hv
        exact_mod_cast (mul_eq_zero.mp hv).resolve_left ha
      rw [complexMk_mul_ofReal a hk, (mk_eq_zero_iff hk).mpr ⟨1, (one_smul ℝ k).symm⟩, tmul_zero]

/-- Two complex polarization vectors have the same gauge equivalence class exactly when they
differ by a complex multiple of the four-momentum, that is, by a gauge transformation. -/
lemma complexMk_eq_complexMk_iff {v w : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (hw : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * w μ = 0) :
    complexMk k w hw = complexMk k v hv ↔ ∃ a : ℂ, w = fun μ => v μ + a * (k μ : ℂ) := by
  have h : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * (w - v) μ = 0 := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hv, hw, sub_zero]
  rw [← sub_eq_zero, ← complexMk_sub hw hv h, complexMk_eq_zero_iff]
  refine exists_congr fun a => ⟨fun e => funext fun μ => ?_, fun e => funext fun μ => ?_⟩
  · have e' := congrFun e μ
    simp only [Pi.sub_apply] at e'
    linear_combination e'
  · rw [e, Pi.sub_apply, add_sub_cancel_left]

/-- For a four-momentum with nonzero Minkowski square, such as that of a massive particle, only
the zero polarization vector has gauge equivalence class zero. -/
lemma complexMk_eq_zero_iff_of_minkowskiProduct_self_ne_zero (hk : ⟪k, k⟫ₘ ≠ 0)
    {v : Fin 1 ⊕ Fin d → ℂ} (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) :
    complexMk k v hv = 0 ↔ v = 0 := by
  rw [complexMk_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [sum_minkowskiMatrix_mul_mul_ofReal] at hv
    obtain rfl := (mul_eq_zero.mp hv).resolve_right (by exact_mod_cast hk)
    funext μ
    simp
  · rintro rfl
    exact ⟨0, funext fun μ => by simp⟩

/-- Every complex polarization at the four-momentum `k` is the gauge equivalence class of some
complex polarization vector satisfying the Lorenz condition. -/
lemma exists_complexMk_eq (x : ℂ ⊗[ℝ] PolarizationSpace k) :
    ∃ v : Fin 1 ⊕ Fin d → ℂ, ∃ hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0,
      complexMk k v hv = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    obtain ⟨ε, hε, rfl⟩ := exists_mk_eq y
    exact ⟨fun μ => z * (ε μ : ℂ), by
      rw [sum_minkowskiMatrix_mul_mul_ofReal, hε, Complex.ofReal_zero, mul_zero],
      complexMk_mul_ofReal z hε _⟩
  | add x y hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨v + w, by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hw, add_zero],
      complexMk_add hv hw _⟩

/-!

## C. Lorentz transformations

-/

/-- A Lorentz transformation `Λ` taking the four-momentum `k` to `p` sends the gauge equivalence
class of a complex polarization vector at `k` to the class at `p` of its Lorentz transform. -/
lemma baseChange_transport_complexMk {Λ : LorentzGroup d} (h : Λ • k = p)
    {v : Fin 1 ⊕ Fin d → ℂ} (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (h' : ∑ μ, ((minkowskiMatrix μ μ * p μ : ℝ) : ℂ) * ∑ ν, (Λ.1 μ ν : ℂ) * v ν = 0) :
    (transport h).baseChange ℂ (complexMk k v hv) =
      complexMk p (fun μ => ∑ ν, (Λ.1 μ ν : ℂ) * v ν) h' := by
  rw [complexMk_eq, complexMk_eq, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    transport_mk, transport_mk,
    mk_congr (ε := Λ • ⟨fun μ => (v μ).re⟩) _ (minkowskiProduct_re_eq_zero h')
      (ext_of_apply fun μ => by simp [smul_eq_sum, Complex.re_sum]),
    mk_congr (ε := Λ • ⟨fun μ => (v μ).im⟩) _ (minkowskiProduct_im_eq_zero h')
      (ext_of_apply fun μ => by simp [smul_eq_sum, Complex.im_sum])]

/-- An element `B` of the lifted little group of the four-momentum `q` sends the gauge equivalence
class of a complex polarization vector at `q` to the class of its transform under the Lorentz
transformation `toLorentzGroup B`. -/
lemma complexLittleGroupRep_complexMk {q : Vector 3}
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap SL2C.toRestrictedLorentzGroup)
    {v : Fin 1 ⊕ Fin 3 → ℂ} (hv : ∑ μ, ((minkowskiMatrix μ μ * q μ : ℝ) : ℂ) * v μ = 0)
    (h' : ∑ μ, ((minkowskiMatrix μ μ * q μ : ℝ) : ℂ) *
      ∑ ν, ((SL2C.toLorentzGroup B.1).1 μ ν : ℂ) * v ν = 0) :
    complexLittleGroupRep q B (complexMk q v hv) =
      complexMk q (fun μ => ∑ ν, ((SL2C.toLorentzGroup B.1).1 μ ν : ℂ) * v ν) h' := by
  rw [complexLittleGroupRep_apply, ← transport_eq_littleGroupRep, baseChange_transport_complexMk]

end Lorentz.Vector.PolarizationSpace
