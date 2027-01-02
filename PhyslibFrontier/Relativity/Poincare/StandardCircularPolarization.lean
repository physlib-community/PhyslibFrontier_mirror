/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import PhyslibFrontier.Relativity.Poincare.PolarizationRepresentation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.CircularPolarization
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexMk
/-!

# Circular polarizations of a moving photon

## i. Overview

A photon with four-momentum `p` on the positive-energy light cone has two circular polarizations.
They are defined for a photon moving along the z axis, where they have helicity `+1` and `-1`.
We call its four-momentum the reference momentum. To define the polarizations at `p`, we carry them
there along the standard Lorentz transformation taking the reference momentum to `p`. This is
`Lorentz.ISL2C.standardCircularPolarization`. A Lorentz transformation preserves the Hermitian
Minkowski product of complex polarizations. So at every momentum the two circular polarizations
are orthogonal, each with Hermitian Minkowski square `-2`, as for the photon moving along the z
axis.

Two results say how this depends on the choices made:

- Another choice of standard transformations multiplies the circular polarization by a phase. It
  is the power `-2 s` of the helicity phase of the little-group element relating the two choices,
  for the polarization with sign `s`. So the line spanned by the circular polarization does not
  depend on the choice.
- A Poincaré transformation carries the circular polarization at a momentum `p` to its value at
  the new momentum, up to the same kind of phase. Here the phase is the power `-2 s` of the
  helicity phase of the Wigner element of the transformation at `p`. It is the value of the
  helicity representation for `-2 s`, which the induced representation applies to the amplitude
  of a photon of that helicity.

A photon state can also be written as a covariant wave function, which gives a complex
polarization at each momentum, with the Poincaré action `Lorentz.ISL2C.polarizationRepresentation`.
A covariant wave function circularly polarized with sign `s` at every momentum stays so under every
Poincaré transformation. So the helicity of a photon does not depend on the frame.

## ii. Key results

- `Lorentz.ISL2C.standardCircularPolarization` : the circular polarization at a momentum on the
  orbit of the reference momentum.
- `Lorentz.ISL2C.standardCircularPolarization_masslessMomentum` : at the reference momentum it is
  the circular polarization itself.
- `Lorentz.ISL2C.standardCircularPolarization_eq_complexMk` : it is the class of the complex
  polarization vector of the circular polarization carried by the standard Lorentz transformation.
- `Lorentz.ISL2C.standardCircularPolarization_ne_zero` : it is not zero.
- `Lorentz.ISL2C.linearIndependent_standardCircularPolarization` : the two circular polarizations
  at a momentum are linearly independent.
- `Lorentz.ISL2C.hermitianMinkowskiForm_standardCircularPolarization_self` and
  `Lorentz.ISL2C.hermitianMinkowskiForm_standardCircularPolarization_neg` : at every momentum the
  two circular polarizations are orthogonal, each with Hermitian Minkowski square `-2`.
- `Lorentz.ISL2C.standardCircularPolarization_eq_smul` : another choice of standard
  transformations changes it by a helicity phase.
- `Lorentz.ISL2C.span_standardCircularPolarization_eq` : the line it spans does not depend on the
  choice.
- `Lorentz.ISL2C.baseChange_transport_standardCircularPolarization` : a Poincaré transformation
  changes it by the helicity phase of its Wigner element.
- `Lorentz.ISL2C.polarizationRepresentation_apply_mem_span_standardCircularPolarization` : a
  covariant wave function of definite helicity keeps it under Poincaré transformations.

## iii. Table of contents

- A. The standard circular polarization
- B. Changing the standard transformations
- C. Poincaré transformations
- D. Covariant wave functions of definite helicity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup TensorProduct
open scoped Lorentz.Vector
open Lorentz.Vector (masslessMomentum circularPolarization circularPolarization_eq helicityPhase
  helicityRepresentation sum_minkowskiMatrix_mul_sum_mul_ofReal)
open Lorentz.Vector.PolarizationSpace (transport transport_mk complexMk complexMk_congr
  complexMk_sum_mul_ofReal hermitianMinkowskiForm hermitianMinkowskiForm_baseChange_transport)

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The standard circular polarization

-/

/-- The circular polarization with sign `s` at a four-momentum `p` on the orbit of the momentum of a
photon of energy `E` moving along the z axis. It is the circular polarization of that photon,
carried to `p` by the standard Lorentz transformation `L p`. Here `c` is the speed of light. -/
noncomputable def standardCircularPolarization
    (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)
    {p : Vector 3} (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace p :=
  (transport (L.toLorentzGroup_smul_eq hp)).baseChange ℂ (circularPolarization c E s)

variable (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)

/-- If the standard Lorentz transformation at the momentum of a photon moving along the z axis is
the identity, then carrying the circular polarization of that photon by it leaves the polarization
unchanged. -/
lemma standardCircularPolarization_masslessMomentum (hL : L (masslessMomentum c E (2 : Fin 3)) = 1)
    (hp : masslessMomentum c E (2 : Fin 3) ∈
      MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    standardCircularPolarization L s hp = circularPolarization c E s := by
  rw [standardCircularPolarization, circularPolarization_eq, map_add, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, Lorentz.Vector.PolarizationSpace.transport_apply_of_eq_one
      (by rw [hL, map_one]), Lorentz.Vector.PolarizationSpace.transport_apply_of_eq_one
      (by rw [hL, map_one]), ← circularPolarization_eq]

/-- The circular polarization with sign `s` at a four-momentum is the gauge equivalence class of
the complex circular polarization vector carried to that four-momentum by the standard Lorentz
transformation. -/
lemma standardCircularPolarization_eq_complexMk {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (h : ∑ μ, ((minkowskiMatrix μ μ * p μ : ℝ) : ℂ) *
      (((toLorentzGroup (L p) • Lorentz.Vector.basis (Sum.inr 0)) μ : ℂ) + (s : ℤ) * Complex.I *
        ((toLorentzGroup (L p) • Lorentz.Vector.basis (Sum.inr 1)) μ : ℂ)) = 0) :
    standardCircularPolarization L s hp = complexMk p (fun μ =>
      ((toLorentzGroup (L p) • Lorentz.Vector.basis (Sum.inr 0)) μ : ℂ) + (s : ℤ) * Complex.I *
        ((toLorentzGroup (L p) • Lorentz.Vector.basis (Sum.inr 1)) μ : ℂ)) h := by
  have hε (i : Fin 2) :
      ⟪p, toLorentzGroup (L p) • Lorentz.Vector.basis (Sum.inr i.castSucc)⟫ₘ = 0 := by
    rw [L.minkowskiProduct_toLorentzGroup_smul hp]
    exact Lorentz.Vector.minkowskiProduct_masslessMomentum_basis_inr_of_ne
      (Fin.castSucc_lt_last i).ne
  have h' : ∑ μ, ((minkowskiMatrix μ μ * p μ : ℝ) : ℂ) * ∑ i, ![(1 : ℂ), (s : ℤ) * Complex.I] i *
      ((toLorentzGroup (L p) • Lorentz.Vector.basis (Sum.inr i.castSucc)) μ : ℂ) = 0 := by
    rw [sum_minkowskiMatrix_mul_sum_mul_ofReal]
    simp [hε]
  rw [complexMk_congr h h' (funext fun μ => by simp [Fin.sum_univ_two]),
    complexMk_sum_mul_ofReal _ _ hε, Fin.sum_univ_two, standardCircularPolarization,
    circularPolarization_eq, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    Lorentz.Vector.linearPolarization_eq_mk, Lorentz.Vector.linearPolarization_eq_mk, transport_mk,
    transport_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The circular polarization of a photon of nonzero energy moving along the z axis stays nonzero
when carried to another momentum by the standard Lorentz transformation. -/
lemma standardCircularPolarization_ne_zero (hE : E ≠ 0) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    standardCircularPolarization L s hp ≠ 0 := by
  intro h0
  have hid : (transport (inv_smul_eq_iff.mpr (L.toLorentzGroup_smul_eq hp).symm)).comp
      (transport (L.toLorentzGroup_smul_eq hp)) = LinearMap.id :=
    LinearMap.ext (Lorentz.Vector.PolarizationSpace.transport_inv_transport _)
  have h1 := congrArg ((transport (inv_smul_eq_iff.mpr
    (L.toLorentzGroup_smul_eq hp).symm)).baseChange ℂ) h0
  rw [standardCircularPolarization, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hid,
    LinearMap.baseChange_id, map_zero, LinearMap.id_apply] at h1
  obtain rfl | rfl := Int.units_eq_one_or s
  · exact (Lorentz.Vector.linearIndependent_circularPolarization (c := c) hE).ne_zero 0 h1
  · exact (Lorentz.Vector.linearIndependent_circularPolarization (c := c) hE).ne_zero 1 h1

/-- The two circular polarizations of a photon of nonzero energy moving along the z axis stay
linearly independent when carried to another momentum by the standard Lorentz transformation. -/
lemma linearIndependent_standardCircularPolarization (hE : E ≠ 0) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    LinearIndependent ℂ
      ![standardCircularPolarization L 1 hp, standardCircularPolarization L (-1) hp] := by
  have h := (Lorentz.Vector.linearIndependent_circularPolarization (c := c) hE).map'
    ((transport (L.toLorentzGroup_smul_eq hp)).baseChange ℂ)
    (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective
      (Lorentz.Vector.PolarizationSpace.baseChange_transport_inv_baseChange_transport _)))
  convert h using 1
  ext i
  fin_cases i <;> rfl

/-- The Hermitian Minkowski product of two circular polarizations at a four-momentum on the orbit
of the momentum of a photon moving along the z axis is `-2` when their helicities agree and zero
when they are opposite. -/
lemma hermitianMinkowskiForm_standardCircularPolarization (s' : ℤˣ) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    hermitianMinkowskiForm p (standardCircularPolarization L s hp)
      (standardCircularPolarization L s' hp) = -1 - ((s : ℤ) * (s' : ℤ) : ℂ) := by
  rw [standardCircularPolarization, standardCircularPolarization,
    hermitianMinkowskiForm_baseChange_transport,
    Lorentz.Vector.hermitianMinkowskiForm_circularPolarization]

/-- The circular polarization at a four-momentum on the orbit of the momentum of a photon moving
along the z axis has Hermitian Minkowski square `-2`. -/
@[simp]
lemma hermitianMinkowskiForm_standardCircularPolarization_self {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    hermitianMinkowskiForm p (standardCircularPolarization L s hp)
      (standardCircularPolarization L s hp) = -2 := by
  rw [standardCircularPolarization, hermitianMinkowskiForm_baseChange_transport,
    Lorentz.Vector.hermitianMinkowskiForm_circularPolarization_self]

/-- The two circular polarizations at a four-momentum on the orbit of the momentum of a photon
moving along the z axis, of opposite helicities, are orthogonal in the Hermitian Minkowski
product. -/
@[simp]
lemma hermitianMinkowskiForm_standardCircularPolarization_neg {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    hermitianMinkowskiForm p (standardCircularPolarization L s hp)
      (standardCircularPolarization L (-s) hp) = 0 := by
  rw [standardCircularPolarization, standardCircularPolarization,
    hermitianMinkowskiForm_baseChange_transport,
    Lorentz.Vector.hermitianMinkowskiForm_circularPolarization_neg]

/-!

## B. Changing the standard transformations

-/

/-- Carrying the circular polarization of a photon moving along the z axis to another momentum by
a different choice of standard Lorentz transformations changes it only by a power of a helicity
phase. -/
lemma standardCircularPolarization_eq_smul (hE : E ≠ 0)
    (L' : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    standardCircularPolarization L' s hp =
      (helicityPhase c hE ⟨(L p)⁻¹ * L' p, L.inv_mul_mem_comap_stabilizer L' hp⟩ : ℂ) ^
        (-2 * (s : ℤ)) • standardCircularPolarization L s hp :=
  Lorentz.Vector.baseChange_transport_circularPolarization hE _
    (mul_inv_cancel_left (L p) (L' p)).symm (L.toLorentzGroup_smul_eq hp)
    (L'.toLorentzGroup_smul_eq hp) s

/-- The line spanned by the circular polarization of a photon moving along the z axis, carried to
another momentum by a standard Lorentz transformation, does not depend on the choice of that
transformation. -/
lemma span_standardCircularPolarization_eq (hE : E ≠ 0)
    (L' : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ℂ ∙ standardCircularPolarization L' s hp = ℂ ∙ standardCircularPolarization L s hp :=
  Lorentz.Vector.span_baseChange_transport_circularPolarization_eq hE
    (L.toLorentzGroup_smul_eq hp) (L'.toLorentzGroup_smul_eq hp) s

/-!

## C. Poincaré transformations

-/

/-- A Poincaré transformation carries a photon's circular polarization, obtained from that of a
photon moving along the z axis by the standard Lorentz transformation, to the one obtained in the
same way at the new momentum, up to a power of the helicity phase of its Wigner element. -/
lemma baseChange_transport_standardCircularPolarization (hE : E ≠ 0) (g : ISL2C)
    {p k : Vector 3} (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (hk : k ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (h : toLorentzGroup g.lorentz • p = k) :
    (transport h).baseChange ℂ (standardCircularPolarization L s hp) =
      (helicityPhase c hE ⟨wignerElement L g p, L.wignerElement_mem_comap_stabilizer g hp⟩ : ℂ) ^
        (-2 * (s : ℤ)) • standardCircularPolarization L s hk := by
  have hgk : momentumAction.smul g p = k := by
    rw [momentumAction_smul, ← h]
    rfl
  have hW := lorentz_eq_mul_wignerElement L g p
  rw [hgk] at hW
  have h₂ : toLorentzGroup (g.lorentz * L p) • masslessMomentum c E (2 : Fin 3) = k := by
    rw [map_mul, mul_smul, L.toLorentzGroup_smul_eq hp, h]
  rw [standardCircularPolarization, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← Lorentz.Vector.PolarizationSpace.transport_eq_comp_transport (map_mul _ _ _)
      (L.toLorentzGroup_smul_eq hp) h h₂]
  exact Lorentz.Vector.baseChange_transport_circularPolarization hE _
    ((congrArg (· * L p) hW).trans (by group)) (L.toLorentzGroup_smul_eq hk) h₂ s

/-- A Poincaré transformation carries a photon's circular polarization with sign `s`, obtained from
that of a photon moving along the z axis by the standard Lorentz transformation, to the one at the
new momentum times the phase by which its Wigner element acts in the helicity representation for
`-2 s`. -/
lemma baseChange_transport_standardCircularPolarization_eq_helicityRepresentation (hE : E ≠ 0)
    (g : ISL2C) {p k : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (hk : k ∈ MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (h : toLorentzGroup g.lorentz • p = k) :
    (transport h).baseChange ℂ (standardCircularPolarization L s hp) =
      helicityRepresentation c hE (-2 * (s : ℤ))
        ⟨wignerElement L g p, L.wignerElement_mem_comap_stabilizer g hp⟩ 1 •
        standardCircularPolarization L s hk := by
  rw [baseChange_transport_standardCircularPolarization L s hE g hp hk h,
    Lorentz.Vector.helicityRepresentation_apply, mul_one]

/-!

## D. Covariant wave functions of definite helicity

-/

variable (ℏ : ℝ)

/-- A Poincaré transformation keeps the sign of a circularly polarized covariant photon wave
function and multiplies its amplitude by a phase. -/
lemma polarizationRepresentation_apply_of_eq_smul_standardCircularPolarization (hE : E ≠ 0)
    (g : ISL2C)
    (ψ : (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) (a : ℂ)
    (hψ : ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k) = a • standardCircularPolarization L s
      (toRestrictedLorentzGroup g⁻¹.lorentz • k).2) :
    polarizationRepresentation ℏ _ g ψ k =
      ((translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) *
        (helicityPhase c hE ⟨wignerElement L g (toRestrictedLorentzGroup g⁻¹.lorentz • k),
          L.wignerElement_mem_comap_stabilizer g (toRestrictedLorentzGroup g⁻¹.lorentz • k).2⟩ :
            ℂ) ^ (-2 * (s : ℤ)) * a) • standardCircularPolarization L s k.2 := by
  rw [polarizationRepresentation_apply, hψ, map_smul,
    baseChange_transport_standardCircularPolarization L s hE g _ k.2, smul_smul, smul_smul]
  exact congrArg (· • standardCircularPolarization L s k.2) (mul_right_comm _ _ _)

/-- The helicity of a covariant photon wave function of definite circular polarization does not
depend on the frame. -/
lemma polarizationRepresentation_apply_mem_span_standardCircularPolarization (hE : E ≠ 0)
    (g : ISL2C)
    (ψ : (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (hψ : ∀ k, ψ k ∈ ℂ ∙ standardCircularPolarization L s k.2)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    polarizationRepresentation ℏ _ g ψ k ∈ ℂ ∙ standardCircularPolarization L s k.2 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hψ (toRestrictedLorentzGroup g⁻¹.lorentz • k))
  rw [polarizationRepresentation_apply_of_eq_smul_standardCircularPolarization L s ℏ hE g ψ k a
    ha.symm]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Lorentz.ISL2C
