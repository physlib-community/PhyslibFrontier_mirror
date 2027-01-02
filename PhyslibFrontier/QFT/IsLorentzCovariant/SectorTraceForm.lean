/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.IsLorentzCovariant.SectorMeanCharge
public import PhyslibFrontier.QFT.MomentumSector.SectorTraceForm
public import PhyslibFrontier.QFT.IsLorentzCovariant.InternalSymmetryAlgebra
/-!

# Lorentz covariance of the trace form

## i. Overview

Two symmetries `Q` and `R` commuting with the momentum operators act on the sharp states of
momentum `p` through `sectorAction p Q` and `sectorAction p R` (Weinberg's `b(p)`). Their trace
form `sectorTraceForm p Q R` is the trace of the product of these actions divided by the number
of states, Weinberg's `g(p)` up to this normalization. A Lorentz-covariant state action carries
the sharp states of `p` onto those of the transformed momentum. So the trace form is carried
along with the momentum, as long as both symmetries are transformed too.

Internal symmetries commute with the whole state action. Their trace form is then the same at
every momentum of a Lorentz orbit. For a positive mass, when the group acts through every proper
orthochronous Lorentz transformation, the mass shell is a single orbit. So internal symmetries
have the same trace form on every sector of the shell as on the particle at rest. This needs
neither scattering nor continuity.

Consider symmetries commuting with translations and with zero trace on every sector of the shell.
Elastic scattering makes their trace form an affine function of the four-momentum on the shell.
This is the Minkowski product of a four-vector with the four-momentum plus a constant. An
orthochronous Lorentz transformation preserving scattering transforms this four-vector as a
Lorentz vector and keeps the constant. A transformation leaving both symmetries unchanged
therefore fixes the four-vector.

When the one-particle states carry an inner product, the trace form of a Hermitian symmetry with
itself is never negative. For a massive particle whose sharp states lie on its mass shell, an
internal symmetry is fixed by its action on the particle at rest. So a nonzero Hermitian internal
symmetry has a positive trace form with itself on every sector of the shell. This is the
positive invariant form which makes the internal symmetry algebra compact in Weinberg's argument.

## ii. Key results

- `PairChannel.IsLorentzCovariant.sectorTraceForm_conj` : Lorentz covariance of the trace form.
- `PairChannel.IsLorentzCovariant.sectorTraceForm_smul_of_conj_eq` : internal symmetries have
  the same trace form along a Lorentz orbit.
- `PairChannel.IsLorentzCovariant.sectorTraceForm_eq_of_mem_massShell` : internal symmetries
  have the same trace form on every sector of a massive shell.
- `PairChannel.IsLorentzCovariant.sectorTraceForm_conj_eq_minkowskiProduct_add` : the
  four-vector of an affine trace form transforms as a Lorentz vector.
- `PairChannel.IsLorentzCovariant.smul_eq_of_conj_eq_of_sectorTraceForm_eq_minkowskiProduct_add` :
  a Lorentz transformation leaving two symmetries unchanged fixes the four-vector of their trace
  form.
- `PairChannel.IsLorentzCovariant.sectorTraceForm_self_pos_iff_of_mem_massShell` : a Hermitian
  internal symmetry has a positive trace form with itself on the shell exactly when it is
  nonzero.

## iii. Table of contents

- A. Lorentz covariance of the trace form
- B. Internal symmetries
- C. Affine trace forms on a mass shell
- D. Hermitian internal symmetries

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the trace `g(p)` of products of the matrices `b(p)`
  [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the Lorentz transformation of the generators commuting with the momentum
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Lorentz.Vector

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebraic

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {Λ : G →* LorentzGroup d} {U : G →* (H ≃ₗ[ℂ] H)}
variable (h : IsLorentzCovariant P Λ U) {p : Lorentz.Vector d}
include h

/-!

## A. Lorentz covariance of the trace form

-/

/-- The trace form of two symmetries commuting with translations is unchanged when both
symmetries and the momentum are transformed by a Lorentz transformation preserving
scattering. -/
lemma IsLorentzCovariant.sectorTraceForm_conj {g : G} (hs : U g ∈ symmetryGroup S)
    (Q R : translationCentralizer S P) (p : Lorentz.Vector d) :
    sectorTraceForm (Λ g • p)
        ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩
        ⟨(U g).conj R, (h.conj_mem_translationCentralizer_iff hs).mpr R.2⟩ =
      sectorTraceForm p Q R := by
  rw [sectorTraceForm_apply, sectorTraceForm_apply, h.sectorAction_conj hs,
    h.sectorAction_conj hs, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', h.finrank_momentumSector_smul, Module.End.mul_eq_comp]

/-- The trace form of two symmetries commuting with translations, both transformed by a Lorentz
transformation preserving scattering, is their original trace form at the inversely
transformed momentum. -/
lemma IsLorentzCovariant.sectorTraceForm_conj_apply {g : G} (hs : U g ∈ symmetryGroup S)
    (Q R : translationCentralizer S P) (p : Lorentz.Vector d) :
    sectorTraceForm p ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩
        ⟨(U g).conj R, (h.conj_mem_translationCentralizer_iff hs).mpr R.2⟩ =
      sectorTraceForm (Λ g⁻¹ • p) Q R := by
  rw [← h.sectorTraceForm_conj hs Q R (Λ g⁻¹ • p), smul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul]

/-- A little group element preserving scattering leaves unchanged the trace form at the fixed
momentum of two symmetries commuting with translations when it transforms both of them. -/
lemma IsLorentzCovariant.sectorTraceForm_conj_of_mem_comap_stabilizer
    (g : (MulAction.stabilizer (LorentzGroup d) p).comap Λ) (hs : U g.1 ∈ symmetryGroup S)
    (Q R : translationCentralizer S P) :
    sectorTraceForm p ⟨(U g.1).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩
        ⟨(U g.1).conj R, (h.conj_mem_translationCentralizer_iff hs).mpr R.2⟩ =
      sectorTraceForm p Q R := by
  have he := h.sectorTraceForm_conj hs Q R p
  rwa [MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp g.2)] at he

/-!

## B. Internal symmetries

-/

variable {Q R : translationCentralizer S P}

/-- Two internal symmetries have the same trace form at two Lorentz-related momenta. -/
lemma IsLorentzCovariant.sectorTraceForm_smul_of_conj_eq (g : G)
    (hQ : (U g).conj (Q : Module.End ℂ H) = Q) (hR : (U g).conj (R : Module.End ℂ H) = R)
    (p : Lorentz.Vector d) :
    sectorTraceForm (Λ g • p) Q R = sectorTraceForm p Q R := by
  rw [sectorTraceForm_apply, sectorTraceForm_apply, h.sectorAction_of_conj_eq g hQ,
    h.sectorAction_of_conj_eq g hR, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', h.finrank_momentumSector_smul, Module.End.mul_eq_comp]

variable {c : SpeedOfLight} {m : ℝ}

/-- For a positive mass, when the group acts through every proper orthochronous Lorentz
transformation, two internal symmetries have the same trace form on every sector of the mass
shell as on the particle at rest. -/
lemma IsLorentzCovariant.sectorTraceForm_eq_of_mem_massShell
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hQ : ∀ g, (U g).conj (Q : Module.End ℂ H) = Q) (hR : ∀ g, (U g).conj (R : Module.End ℂ H) = R)
    (hp : p ∈ massShell c m) :
    sectorTraceForm p Q R = sectorTraceForm (restMomentum c m) Q R := by
  obtain ⟨g, rfl⟩ := exists_smul_restMomentum_eq_of_restricted_le_range hΛ hm hp
  exact h.sectorTraceForm_smul_of_conj_eq g (hQ g) (hR g) _

/-- For a positive mass, when the group acts through every proper orthochronous Lorentz
transformation, the trace form of two internal symmetries minus the product of their mean
charges is the same on every sector of the mass shell as on the particle at rest. -/
lemma IsLorentzCovariant.sectorTraceForm_sub_eq_of_mem_massShell
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hQ : ∀ g, (U g).conj (Q : Module.End ℂ H) = Q) (hR : ∀ g, (U g).conj (R : Module.End ℂ H) = R)
    (hp : p ∈ massShell c m) :
    sectorTraceForm p Q R - sectorMeanCharge p Q * sectorMeanCharge p R =
      sectorTraceForm (restMomentum c m) Q R -
        sectorMeanCharge (restMomentum c m) Q * sectorMeanCharge (restMomentum c m) R := by
  rw [h.sectorTraceForm_eq_of_mem_massShell hΛ hm hQ hR hp,
    h.sectorMeanCharge_eq_of_mem_massShell hΛ hm hQ hp,
    h.sectorMeanCharge_eq_of_mem_massShell hΛ hm hR hp]

/-!

## C. Affine trace forms on a mass shell

-/

variable {a a' : Lorentz.Vector d} {b b' : ℝ}

/-- When the trace form of two symmetries commuting with translations is an affine function of
the four-momentum on the mass shell, an orthochronous Lorentz transformation preserving
scattering gives the transformed symmetries the affine trace form with the transformed
four-vector and the same constant. -/
lemma IsLorentzCovariant.sectorTraceForm_conj_eq_minkowskiProduct_add {g : G}
    (hs : U g ∈ symmetryGroup S) (hg : LorentzGroup.IsOrthochronous (Λ g))
    (hQR : ∀ p ∈ massShell c m, sectorTraceForm p Q R = ((⟪a, p⟫ₘ + b : ℝ) : ℂ))
    (hp : p ∈ massShell c m) :
    sectorTraceForm p ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩
        ⟨(U g).conj R, (h.conj_mem_translationCentralizer_iff hs).mpr R.2⟩ =
      ((⟪Λ g • a, p⟫ₘ + b : ℝ) : ℂ) := by
  rw [h.sectorTraceForm_conj_apply hs, map_inv, hQR _ (inv_smul_mem_massShell hg hp),
    minkowskiProduct_inv_smul]

/-- For a nonzero mass in at least one space dimension, when two symmetries commuting with
translations and their transforms under an orthochronous Lorentz transformation preserving
scattering have affine trace forms on the mass shell, the four-vector of the transformed trace
form is the transformed four-vector and the two constants are equal. -/
lemma IsLorentzCovariant.eq_smul_and_eq_of_sectorTraceForm_conj_eq_minkowskiProduct_add
    (hm : m ≠ 0) (hd : 1 ≤ d) {g : G} (hs : U g ∈ symmetryGroup S)
    (hg : LorentzGroup.IsOrthochronous (Λ g))
    (hQR : ∀ p ∈ massShell c m, sectorTraceForm p Q R = ((⟪a, p⟫ₘ + b : ℝ) : ℂ))
    (hQR' : ∀ p ∈ massShell c m,
      sectorTraceForm p ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩
        ⟨(U g).conj R, (h.conj_mem_translationCentralizer_iff hs).mpr R.2⟩ =
      ((⟪a', p⟫ₘ + b' : ℝ) : ℂ)) :
    a' = Λ g • a ∧ b' = b :=
  eq_and_eq_of_forall_mem_massShell_minkowskiProduct_add_eq hm hd fun _ hp =>
    Complex.ofReal_injective <|
      (hQR' _ hp).symm.trans (h.sectorTraceForm_conj_eq_minkowskiProduct_add hs hg hQR hp)

/-- For a nonzero mass in at least one space dimension, an orthochronous Lorentz transformation
leaving two symmetries commuting with translations unchanged also leaves unchanged the
four-vector of their trace form, when this is an affine function of the four-momentum on the
mass shell. -/
lemma IsLorentzCovariant.smul_eq_of_conj_eq_of_sectorTraceForm_eq_minkowskiProduct_add
    (hm : m ≠ 0) (hd : 1 ≤ d) {g : G} (hg : LorentzGroup.IsOrthochronous (Λ g))
    (hQ : (U g).conj (Q : Module.End ℂ H) = Q) (hR : (U g).conj (R : Module.End ℂ H) = R)
    (hQR : ∀ p ∈ massShell c m, sectorTraceForm p Q R = ((⟪a, p⟫ₘ + b : ℝ) : ℂ)) :
    Λ g • a = a := by
  refine (eq_and_eq_of_forall_mem_massShell_minkowskiProduct_add_eq (c := c) (b := b) (b' := b)
    hm hd fun p hp => Complex.ofReal_injective ?_).1
  have he := h.sectorTraceForm_smul_of_conj_eq g hQ hR ((Λ g)⁻¹ • p)
  rw [smul_inv_smul] at he
  rw [← hQR p hp, he, hQR _ (inv_smul_mem_massShell hg hp), minkowskiProduct_inv_smul]

end Algebraic

/-!

## D. Hermitian internal symmetries

-/

section Hermitian

open scoped ComplexOrder

variable {H : Type*}
variable? [InnerProductOneParticleSpace H] => [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {Λ : G →* LorentzGroup d} {U : G →* (H ≃ₗ[ℂ] H)}
variable (h : IsLorentzCovariant P Λ U) {c : SpeedOfLight} {m : ℝ}
include h

/-- For a massive particle whose sharp states lie on its mass shell and which has finitely many
states at rest, a Hermitian internal symmetry has a positive trace form with itself at rest
exactly when it is nonzero. -/
lemma IsLorentzCovariant.sectorTraceForm_restMomentum_self_pos_iff
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤)
    [FiniteDimensional ℂ (momentumSector P (restMomentum c m))]
    {Q : internalSymmetryAlgebra S P U}
    (hH : ((Q : translationCentralizer S P) : Module.End ℂ H).IsSymmetric) :
    0 < sectorTraceForm (restMomentum c m) (Q : translationCentralizer S P) Q ↔ Q ≠ 0 := by
  rw [sectorTraceForm_self_pos_iff hH, not_iff_not]
  refine ⟨fun h0 => h.injective_sectorAction_restMomentum hΛ hm hs ?_, fun h0 => by
    rw [h0, ZeroMemClass.coe_zero, map_zero]⟩
  simpa only [LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl, map_zero] using h0

/-- For a massive particle whose sharp states lie on its mass shell and which has finitely many
states at rest, a Hermitian internal symmetry has a positive trace form with itself on every
sector of the shell exactly when it is nonzero. -/
lemma IsLorentzCovariant.sectorTraceForm_self_pos_iff_of_mem_massShell
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤)
    [FiniteDimensional ℂ (momentumSector P (restMomentum c m))]
    {Q : internalSymmetryAlgebra S P U}
    (hH : ((Q : translationCentralizer S P) : Module.End ℂ H).IsSymmetric)
    {p : Lorentz.Vector d} (hp : p ∈ massShell c m) :
    0 < sectorTraceForm p (Q : translationCentralizer S P) Q ↔ Q ≠ 0 := by
  rw [h.sectorTraceForm_eq_of_mem_massShell hΛ hm Q.2 Q.2 hp,
    h.sectorTraceForm_restMomentum_self_pos_iff hΛ hm hs hH]

end Hermitian

end PairChannel
