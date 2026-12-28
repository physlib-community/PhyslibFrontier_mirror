/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Basic
public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
/-!

# Massless Dirac spinors as two helicity states

## i. Overview

Take a massless particle of nonzero energy `E` moving along the z axis, with four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. The solutions of the massless Dirac
equation there are fixed by two complex amplitudes, by
`Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv`. The first is the amplitude of
helicity `-1 / 2`, the left-handed part. The second is the amplitude of helicity `1 / 2`, the
right-handed part.

The lifted little group multiplies the first amplitude by the helicity phase and the second by its
complex conjugate. So the spin representation `Fermion.Dirac.littleGroupRep` on the massless
solutions is the sum of two one-dimensional helicity representations,
`Lorentz.Vector.helicityRepresentation` for `1` and for `-1`. Here a state of helicity `λ` picks
up the phase `exp(-I λ θ)` under the rotation by the angle `θ` about the direction of motion, with
`I` the imaginary unit. So the label `n` of the helicity representation is minus twice the
helicity. The map `Fermion.Dirac.helicityEquiv c hE`, with `hE` the proof that the energy is
nonzero, is this equivalence of representations.

Wigner's classification describes a massless particle by its helicity. This equivalence says that
a massless Dirac particle is two such particles, of helicity `-1 / 2` and `1 / 2`. The chirality
`γ⁵`, written `gamma5`, tells them apart: it is `-1` on the first amplitude and `1` on the second.

An `SL(2, ℂ)` matrix `A` that moves the momentum along the z axis to the four-momentum `p` carries
these solutions to solutions at `p`. The left-handed spinor becomes the first amplitude times the
second column of `A`. The density of each part grows with the energy. It is `p⁰ / q⁰` times the
squared modulus of its amplitude, with `q⁰ = E / c` and `p⁰` the time components. So the chiral
components of the spinor at `p` are at most `√(p⁰ / q⁰)` times the larger amplitude.

Now let `ψ` be a wave function of helicity amplitudes on the orbit of the momentum along the z
axis. Let `L` be a standard Lorentz transformation that depends measurably on the four-momentum.
Let `‖k‖` be the Euclidean norm of the four-momentum `k`, and `n` a natural number. If `‖k‖ ^ n`
and `‖k‖ ^ (n + 1)` times the norm of `ψ k` are integrable, then so is `‖k‖ ^ n` times that of the
spinor at `k`. The Dirac field of a massless one-particle state needs this to have derivatives.

## ii. Key results

- `Fermion.Dirac.helicityEquiv` : the massless solutions along the z axis carry the sum of the
  helicity representations for `1` and `-1`.
- `Fermion.Dirac.gamma5_coe_helicityEquiv_symm_apply` : the chirality changes the sign of the
  amplitude of helicity `-1 / 2` and keeps the amplitude of helicity `1 / 2`.
- `Fermion.Dirac.rep_helicityEquiv_symm_apply` : an `SL(2, ℂ)` matrix carries the solution with
  given helicity amplitudes to the one built from its second column.
- `Fermion.Dirac.star_left_dotProduct_left_rep_helicityEquiv_symm` : the density of the
  transformed left-handed spinor is `p⁰ / q⁰` times the squared modulus of its amplitude.
- `Fermion.Dirac.star_dualRight_dotProduct_dualRight_rep_helicityEquiv_symm` : the same for the
  dual right-handed spinor.
- `Fermion.Dirac.norm_chiralBasis_equivFun_rep_helicityEquiv_symm_le` : each chiral component of
  the transformed solution is at most `√(p⁰ / q⁰)` times the larger amplitude.
- `Fermion.Dirac.integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm` : a wave
  function with integrable moments `n` and `n + 1` gives spinor amplitudes with integrable moment
  `n`.

## iii. Table of contents

- A. The equivalence with the two helicity representations
- B. Helicity and chirality
- C. Density and growth with the momentum
- D. Wave functions on the massless orbit

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, for the helicity representations of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Steane, An introduction to spinors, section VI.A, equation (82), the density
  `φ_R†φ_R + χ_L†χ_L` as the time component of a four-vector.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.E82>. [ref: steane2013_spinors]
* Wikipedia, Weyl equation, subsection Helicity, for the left-handed massless spinor having
  helicity `-1 / 2` and the right-handed one `1 / 2`.
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, pp. 197–198. When the translations of the Euclidean group act
  trivially, the massless representations are labelled by an integer or a half integer. The
  massless Dirac equation is given as an example.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The equivalence with the two helicity representations

-/

/-- The massless solutions of the Dirac equation along the z axis carry the sum of two helicity
representations. Here `E` is the nonzero energy and `c` the speed of light. The equivalence sends
a solution to its two helicity amplitudes. The amplitude of helicity `-1 / 2` carries the helicity
representation for `1`. The amplitude of helicity `1 / 2` carries the helicity representation for
`-1`. -/
noncomputable def helicityEquiv (c : SpeedOfLight) (hE : E ≠ 0) :
    (littleGroupRep c 0 (masslessMomentum c E 2)).Equiv
      ((helicityRepresentation c hE 1).prod (helicityRepresentation c hE (-1))) :=
  Representation.Equiv.mk (momentumSpaceSolutionsMasslessMomentumEquiv c hE)
    (fun A => LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        momentumSpaceSolutionsMasslessMomentumEquiv_littleGroupRep_apply hE,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Representation.prod_apply_apply,
        helicityRepresentation_apply, helicityRepresentation_apply, zpow_one, zpow_neg_one,
        Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv])

variable (hE : E ≠ 0)

/-- The two helicity amplitudes of a massless solution along the z axis. The first is the
spin-down component of its left-handed spinor. The second is the spin-up component of its dual
right-handed spinor. -/
@[simp]
lemma helicityEquiv_apply (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    helicityEquiv c hE u = (u.1.left.val 1, u.1.dualRight.val 0) := rfl

/-- The massless solution along the z axis with helicity amplitudes `a`. Its left-handed spinor is
`a.1 • basis 1` and its dual right-handed spinor is `a.2 • basis 0`. -/
@[simp]
lemma coe_helicityEquiv_symm_apply (a : ℂ × ℂ) :
    ((helicityEquiv c hE).symm a : Dirac) =
      ⟨a.1 • LeftHandedWeyl.basis 1, a.2 • DualRightHandedWeyl.basis 0⟩ := rfl

/-- An element `A` of the little group acts on the helicity amplitudes by phases. It multiplies the
amplitude of helicity `-1 / 2` by the helicity phase of `A`. It multiplies the amplitude of
helicity `1 / 2` by the inverse of this phase. -/
lemma helicityEquiv_littleGroupRep_apply
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (masslessMomentum c E 2)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    helicityEquiv c hE (littleGroupRep c 0 _ A u) =
      ((helicityPhase c hE A : ℂ) * (helicityEquiv c hE u).1,
        (helicityPhase c hE A : ℂ) ^ (-1 : ℤ) * (helicityEquiv c hE u).2) := by
  refine (Representation.IntertwiningMap.isIntertwining _ _
    (helicityEquiv c hE).toIntertwiningMap A u).trans ?_
  rw [Representation.prod_apply_apply, helicityRepresentation_apply,
    helicityRepresentation_apply, zpow_one]
  rfl

/-!

## B. Helicity and chirality

-/

/-- The chirality `γ⁵`, written `gamma5`, of a massless solution along the z axis in terms of its
helicity amplitudes `a`. It changes the sign of the amplitude of helicity `-1 / 2`, the
left-handed part. It keeps the amplitude of helicity `1 / 2`, the right-handed part. So the
helicity is half the chirality. -/
lemma gamma5_coe_helicityEquiv_symm_apply (a : ℂ × ℂ) :
    gamma5 ((helicityEquiv c hE).symm a) = (helicityEquiv c hE).symm (-a.1, a.2) := by
  rw [coe_helicityEquiv_symm_apply, coe_helicityEquiv_symm_apply, gamma5_apply_mk]
  exact congrArg₂ Dirac.mk (neg_smul a.1 _).symm rfl

/-!

## C. Density and growth with the momentum

-/

open Lorentz.SL2C Matrix

/-- An `SL(2, ℂ)` matrix `A` carries the massless solution along the z axis with helicity
amplitudes `a` to a solution built from its second column. The left-handed spinor is `a.1` times
the second column of `A`. The dual right-handed spinor is `a.2` times the conjugate spinor
`(star (A.1 1 1), -star (A.1 0 1))`. -/
lemma rep_helicityEquiv_symm_apply (A : SL(2, ℂ)) (a : ℂ × ℂ) :
    rep A ((helicityEquiv c hE).symm a) =
      ⟨⟨a.1 • ![A.1 0 1, A.1 1 1]⟩, ⟨a.2 • ![star (A.1 1 1), -star (A.1 0 1)]⟩⟩ := by
  rw [coe_helicityEquiv_symm_apply, rep_apply_mk, LeftHandedWeyl.rep_apply,
    DualRightHandedWeyl.rep_apply, inverse_coe, SpecialLinearGroup.coe_inv, adjugate_fin_two]
  congr 2 <;> ext i <;> fin_cases i <;>
    simp [LeftHandedWeyl.basis_val, DualRightHandedWeyl.basis_val, mulVec_smul]

/-- Let `A` be an `SL(2, ℂ)` matrix and `p` the four-momentum to which it moves the momentum
along the z axis. The left-handed spinor `φ` of the solution with helicity amplitudes `a`,
transformed by `A`, has the density `star φ.val ⬝ᵥ φ.val = p⁰ / q⁰ * ‖a.1‖ ^ 2`. Here `E` is the
energy of the momentum along the z axis and `c` the speed of light. `q⁰ = E / c` is the time
component of the momentum along the z axis and `p⁰` that of `p`. -/
lemma star_left_dotProduct_left_rep_helicityEquiv_symm (A : SL(2, ℂ)) (a : ℂ × ℂ) :
    star (rep A ((helicityEquiv c hE).symm a)).left.val ⬝ᵥ
        (rep A ((helicityEquiv c hE).symm a)).left.val =
      (((toLorentzGroup A • masslessMomentum c E (2 : Fin 3)).timeComponent / (E / c.val) *
        ‖a.1‖ ^ 2 : ℝ) : ℂ) := by
  rw [timeComponent_toLorentzGroup_smul_masslessMomentum,
    mul_div_cancel_left₀ _ (div_ne_zero hE c.pos.ne'), rep_helicityEquiv_symm_apply]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, cons_val_zero, cons_val_one]
  push_cast
  simp only [← Complex.mul_conj']
  ring

/-- Let `A` be an `SL(2, ℂ)` matrix and `p` the four-momentum to which it moves the momentum
along the z axis. The dual right-handed spinor `χ` of the solution with helicity amplitudes `a`,
transformed by `A`, has the density `star χ.val ⬝ᵥ χ.val = p⁰ / q⁰ * ‖a.2‖ ^ 2`. Here `E` is the
energy of the momentum along the z axis and `c` the speed of light. `q⁰ = E / c` is the time
component of the momentum along the z axis and `p⁰` that of `p`. -/
lemma star_dualRight_dotProduct_dualRight_rep_helicityEquiv_symm (A : SL(2, ℂ)) (a : ℂ × ℂ) :
    star (rep A ((helicityEquiv c hE).symm a)).dualRight.val ⬝ᵥ
        (rep A ((helicityEquiv c hE).symm a)).dualRight.val =
      (((toLorentzGroup A • masslessMomentum c E (2 : Fin 3)).timeComponent / (E / c.val) *
        ‖a.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [timeComponent_toLorentzGroup_smul_masslessMomentum,
    mul_div_cancel_left₀ _ (div_ne_zero hE c.pos.ne'), rep_helicityEquiv_symm_apply]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, cons_val_zero, cons_val_one]
  push_cast
  simp only [← Complex.mul_conj', map_neg, Complex.conj_conj]
  ring

/-- Let `A` be an `SL(2, ℂ)` matrix and `p` the four-momentum to which it moves the momentum
along the z axis. Each chiral component of the solution with helicity amplitudes `a`, transformed
by `A`, has modulus at most `√(p⁰ / q⁰) ‖a‖`. Here `E` is the energy of the momentum along the z
axis and `c` the speed of light. `q⁰ = E / c` is the time component of the momentum along the z
axis and `p⁰` that of `p`. `‖a‖` is the larger modulus of the two amplitudes. -/
lemma norm_chiralBasis_equivFun_rep_helicityEquiv_symm_le (A : SL(2, ℂ)) (a : ℂ × ℂ) :
    ‖chiralBasis.equivFun (rep A ((helicityEquiv c hE).symm a))‖ ≤
      √((toLorentzGroup A • masslessMomentum c E (2 : Fin 3)).timeComponent / (E / c.val)) *
        ‖a‖ := by
  have hx : 0 ≤ (toLorentzGroup A • masslessMomentum c E (2 : Fin 3)).timeComponent /
      (E / c.val) := by
    rw [timeComponent_toLorentzGroup_smul_masslessMomentum,
      mul_div_cancel_left₀ _ (div_ne_zero hE c.pos.ne')]
    positivity
  refine norm_chiralBasis_equivFun_le_of_re_star_dotProduct_le _ (norm_nonneg a) ?_ ?_
  · rw [star_left_dotProduct_left_rep_helicityEquiv_symm, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le a) 2) hx
  · rw [star_dualRight_dotProduct_dualRight_rep_helicityEquiv_symm, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le a) 2) hx

/-!

## D. Wave functions on the massless orbit

-/

open MeasureTheory LorentzGroup

variable {L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))}
  {ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))}
  {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ}

/-- Let `ψ` be a wave function of helicity amplitudes on the massless orbit, and `L` a standard
Lorentz transformation whose matrix depends measurably on the four-momentum. The spinor amplitude at
the four-momentum `k` is the solution with amplitudes `ψ k` transformed by `L k`. Its chiral
components depend measurably on `k` when `ψ` does. Here measurable means almost everywhere strongly
measurable for the measure `ν` on the orbit. -/
lemma aestronglyMeasurable_chiralBasis_equivFun_rep_helicityEquiv_symm
    (hL : Measurable fun p => (L p).1) (hψ : AEStronglyMeasurable ψ ν) :
    AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      chiralBasis.equivFun (rep (L k) ((helicityEquiv c hE).symm (ψ k)))) ν := by
  have hB : AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3)
      (masslessMomentum c E (2 : Fin 3)) => (L k).1) ν :=
    (hL.comp measurable_subtypeVal).aestronglyMeasurable
  have hg : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × (ℂ × ℂ) =>
      ![x.2.1 * x.1 0 1, x.2.1 * x.1 1 1, x.2.2 * star (x.1 1 1), x.2.2 * -star (x.1 0 1)] := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> fun_prop
  refine (hg.comp_aestronglyMeasurable (hB.prodMk hψ)).congr (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [rep_helicityEquiv_symm_apply, chiralBasis_equivFun_apply]
  rfl

/-- Let `ψ` be a wave function of helicity amplitudes on the massless orbit of positive energy `E`,
and `n` a natural number. If `‖k‖ ^ n` and `‖k‖ ^ (n + 1)` times the norm of `ψ k` are
integrable, then so is `‖k‖ ^ n` times the norm of the chiral components of the spinor amplitudes.
The spinor amplitude at `k` is the solution with amplitudes `ψ k` transformed by `L k`, with `L` a
measurable standard Lorentz transformation. Here `k` is the four-momentum on the orbit and `‖k‖`
its Euclidean norm. -/
lemma integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm (hE : 0 < E)
    (hL : Measurable fun p => (L p).1) (hψ : AEStronglyMeasurable ψ ν) (n : ℕ)
    (h : Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ ^ n * ‖ψ k‖) ν)
    (h' : Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ ^ (n + 1) * ‖ψ k‖) ν) :
    Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ ^ n *
        ‖chiralBasis.equivFun (rep (L k) ((helicityEquiv c hE.ne').symm (ψ k)))‖) ν := by
  refine (h.add (h'.const_mul (c.val / E))).mono'
    (((aestronglyMeasurable_norm_orbit ν).pow n).mul
      (aestronglyMeasurable_chiralBasis_equivFun_rep_helicityEquiv_symm hE.ne' hL hψ).norm)
    (ae_of_all _ fun k => ?_)
  have hx := norm_chiralBasis_equivFun_rep_helicityEquiv_symm_le (c := c) hE.ne' (L k) (ψ k)
  rw [L.toLorentzGroup_smul_eq k.2] at hx
  have h1 := timeComponent_le_norm (k : Lorentz.Vector)
  have h2 : √((k : Lorentz.Vector).timeComponent / (E / c.val)) ≤
      1 + c.val / E * ‖(k : Lorentz.Vector)‖ := by
    refine Real.sqrt_le_iff.2 ⟨add_nonneg zero_le_one
      (mul_nonneg (div_nonneg c.pos.le hE.le) (norm_nonneg _)), ?_⟩
    have h3 : (k : Lorentz.Vector).timeComponent / (E / c.val) ≤
        c.val / E * ‖(k : Lorentz.Vector)‖ := by
      rw [div_div_eq_mul_div, mul_comm, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 c.pos.le) hE.le
    nlinarith [mul_nonneg (div_nonneg c.pos.le hE.le) (norm_nonneg (k : Lorentz.Vector))]
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖(k : Lorentz.Vector)‖ ^ n *
        ‖chiralBasis.equivFun (rep (L k) ((helicityEquiv c hE.ne').symm (ψ k)))‖
      ≤ ‖(k : Lorentz.Vector)‖ ^ n * ((1 + c.val / E * ‖(k : Lorentz.Vector)‖) * ‖ψ k‖) :=
        mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
          (by positivity)
    _ = _ := by simp only [Pi.add_apply]; ring

end Dirac

end Fermion
