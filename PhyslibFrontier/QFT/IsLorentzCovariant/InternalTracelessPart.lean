/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer.InternalSymmetryAlgebra.InternalTracelessPart
public import PhyslibFrontier.QFT.IsLorentzCovariant.TracelessInternalSymmetryIdeal
public import PhyslibFrontier.QFT.IsLorentzCovariant.SectorMeanCharge
/-!

# The traceless part of an internal symmetry of a Lorentz-covariant particle

## i. Overview

The traceless part of an internal symmetry `Q` at a momentum `p` is `Q` minus its mean charge on
the sharp states of momentum `p` times the identity generator.

Here the group acts covariantly, through every proper orthochronous Lorentz transformation, and
the mass is positive. An internal symmetry then has the same mean charge on every sector of the
mass shell, so its traceless part is the same at every momentum of the shell. It has zero trace
on every sector of the shell. The traceless part keeps exactly the internal symmetries with zero
trace on the shell, and its values are exactly these symmetries.

## ii. Key results

- `PairChannel.IsLorentzCovariant.internalTracelessPart_eq_of_mem_massShell` : the traceless part
  is the same at every momentum of a massive shell.
- `PairChannel.IsLorentzCovariant.internalTracelessPart_mem_tracelessInternalSymmetryIdeal` : the
  traceless part has zero trace on every sector of the shell.
- `PairChannel.IsLorentzCovariant.internalTracelessPart_eq_self_iff_mem` : the traceless part
  keeps exactly the internal symmetries with zero trace on the shell.
- `PairChannel.IsLorentzCovariant.range_internalTracelessPart` : the values of the traceless part
  are the internal symmetries with zero trace on the shell.

## iii. Table of contents

- A. Independence of the momentum
- B. The traceless part and the ideal

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` and its abelian part
  [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Lorentz.Vector

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {U : G →* (H ≃ₗ[ℂ] H)} {Λ : G →* LorentzGroup d} (h : IsLorentzCovariant P Λ U)
variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector d} {Q : internalSymmetryAlgebra S P U}
include h

/-!

## A. Independence of the momentum

-/

/-- For a positive mass, the traceless part of an internal symmetry is the same at every momentum
of the mass shell as on the particle at rest. -/
lemma IsLorentzCovariant.internalTracelessPart_eq_of_mem_massShell
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m) (hp : p ∈ massShell c m) :
    internalTracelessPart p Q = internalTracelessPart (restMomentum c m) Q := by
  rw [internalTracelessPart_apply, internalTracelessPart_apply,
    h.sectorMeanCharge_eq_of_mem_massShell hΛ hm (mem_internalSymmetryAlgebra_iff.mp Q.2) hp]

/-!

## B. The traceless part and the ideal

-/

variable (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
  (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0) (hp : p ∈ massShell c m)
include hΛ hm hr hp

/-- For a positive mass, the traceless part of an internal symmetry at a momentum of the mass
shell has zero trace on every sector of the shell. -/
lemma IsLorentzCovariant.internalTracelessPart_mem_tracelessInternalSymmetryIdeal :
    internalTracelessPart p Q ∈ tracelessInternalSymmetryIdeal S P U c m := by
  rw [h.internalTracelessPart_eq_of_mem_massShell hΛ hm hp]
  exact h.sub_smul_internalSymmetryAlgebraOne_mem_tracelessInternalSymmetryIdeal hΛ hm hr Q

/-- For a positive mass, the traceless part of an internal symmetry at a momentum of the mass
shell is the symmetry itself exactly when the symmetry has zero trace on every sector of the
shell. -/
lemma IsLorentzCovariant.internalTracelessPart_eq_self_iff_mem :
    internalTracelessPart p Q = Q ↔ Q ∈ tracelessInternalSymmetryIdeal S P U c m := by
  rw [h.internalTracelessPart_eq_of_mem_massShell hΛ hm hp, internalTracelessPart_eq_self_iff hr,
    h.mem_tracelessInternalSymmetryIdeal_iff_sectorMeanCharge_restMomentum hΛ hm hr]

/-- For a positive mass, the traceless parts of the internal symmetries at a momentum of the mass
shell are exactly the internal symmetries with zero trace on every sector of the shell. -/
lemma IsLorentzCovariant.range_internalTracelessPart :
    (internalTracelessPart p : internalSymmetryAlgebra S P U →ₗ⁅ℂ⁆ _).range =
      (tracelessInternalSymmetryIdeal S P U c m : LieSubalgebra ℂ _) := by
  ext Q
  rw [LieHom.mem_range, LieIdeal.mem_toLieSubalgebra]
  refine ⟨?_, fun hQ => ⟨Q, (h.internalTracelessPart_eq_self_iff_mem hΛ hm hr hp).mpr hQ⟩⟩
  rintro ⟨R, rfl⟩
  exact h.internalTracelessPart_mem_tracelessInternalSymmetryIdeal hΛ hm hr hp

end PairChannel
