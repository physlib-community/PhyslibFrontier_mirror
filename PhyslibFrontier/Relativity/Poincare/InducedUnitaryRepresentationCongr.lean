/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationEquiv
/-!

# Unitarily equivalent spin representations give the same one-particle Hilbert space

## i. Overview

Wigner's one-particle Hilbert space `Lorentz.ISL2C.inducedUnitaryRepresentation` is built from a
unitary representation `D` of the lifted little group of the reference momentum. The same spin can
be written in different spin spaces. For example, a spin-zero particle may have the spin space `ℂ`
or the one-dimensional `ℂ¹`. A unitary equivalence `e` of two spin representations `D` and `D'` is
a linear bijection of their spin spaces. It commutes with the little group and keeps the length of
each spin vector.

On arbitrary wave functions, applying `e` at each momentum is
`Lorentz.ISL2C.inducedRepresentationCongr`. In this module it acts on square-integrable wave
functions. Since `e` keeps lengths, it keeps the norm of every state. The result,
`Lorentz.ISL2C.inducedUnitaryRepresentationCongr`, is an equivalence of the two unitary induced
representations. It keeps transition amplitudes. So unitarily equivalent spin representations
describe the same particle, with the same transition probabilities. The equivalence is compatible
with composing spin equivalences and with changing the standard Lorentz transformations.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationCongr` : unitarily equivalent spin representations
  induce equivalent unitary representations of `ISL(2, ℂ)`.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationCongr` : at almost every momentum, it applies
  the spin equivalence.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationCongr` : it keeps transition amplitudes.
- `Lorentz.ISL2C.inducedUnitaryRepresentationCongr_trans` : the induced equivalences compose.
- `Lorentz.ISL2C.inducedUnitaryRepresentationEquiv_trans_inducedUnitaryRepresentationCongr` : they
  commute with changing the standard transformations.

## iii. Table of contents

- A. The induced equivalence of one-particle Hilbert spaces
- B. Unitarity
- C. Composition and changes of standard transformations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation, which is built from
  the representation of the little group alone.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the remark on the Poincaré-invariant scalar product with the invariant
  measure on the mass shell.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 191. Representations with the same momentum orbit and equivalent
  representations of the little group are equivalent.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/191>.
  [ref: wigner_1939]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory

variable {q : Vector 3} {E E' E'' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup E'']
  [InnerProductSpace ℂ E'']
  (ℏ : ℝ) (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1)
  {D : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E}
  {D' : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E'}
  (e : D.Equiv D') (he : ∀ v, ‖e v‖ = ‖v‖)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  (hD₂ : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E' => D' x.1 x.2)
  (hD₂' : ∀ W v, ‖D' W v‖ = ‖v‖)
  (μ : Measure (MulAction.orbit (restricted 3) q))
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]

/-!

## A. The induced equivalence of one-particle Hilbert spaces

-/

/-- Unitarily equivalent spin representations induce equivalent unitary representations of
`ISL(2, ℂ)` on the one-particle Hilbert spaces. Here `e` is an equivalence of the continuous unitary
spin representations `D` and `D'` of the lifted little group. It keeps the length of each spin
vector. Here `ℏ` is the reduced Planck constant. The matrices of the standard Lorentz
transformations `L` depend measurably on the four-momentum. The measure `μ` on the orbit is
Lorentz invariant. The equivalence applies `e` to the spin state of a wave function at each
momentum. -/
def inducedUnitaryRepresentationCongr :
    (inducedUnitaryRepresentation ℏ L hL D hD hD' μ).Equiv
      (inducedUnitaryRepresentation ℏ L hL D' hD₂ hD₂' μ) :=
  let eL : E →L[ℂ] E' := (LinearIsometry.mk e.toLinearMap he).toContinuousLinearMap
  let eL' : E' →L[ℂ] E := (LinearIsometry.mk e.symm.toLinearMap fun v =>
    (he _).symm.trans (congrArg norm (e.apply_symm_apply v))).toContinuousLinearMap
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (eL.compLpₗ 2 μ) (eL'.compLpₗ 2 μ)
      (LinearMap.ext fun f => Lp.ext (by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.compLpₗ_apply, LinearMap.id_apply]
        filter_upwards [eL.coeFn_compLp (eL'.compLp f), eL'.coeFn_compLp f] with k hk hk'
        rw [hk, hk']
        exact e.apply_symm_apply (f k)))
      (LinearMap.ext fun f => Lp.ext (by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.compLpₗ_apply, LinearMap.id_apply]
        filter_upwards [eL'.coeFn_compLp (eL.compLp f), eL.coeFn_compLp f] with k hk hk'
        rw [hk, hk']
        exact e.symm_apply_apply (f k))))
    (fun g => by
      refine LinearMap.ext fun f => Lp.ext ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap,
        ContinuousLinearMap.compLpₗ_apply]
      filter_upwards [eL.coeFn_compLp (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f),
        coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f,
        coeFn_inducedUnitaryRepresentation ℏ L hL D' hD₂ hD₂' μ g (eL.compLp f),
        inducedRepresentation_ae_eq ℏ L D' g (eL.coeFn_compLp' f)] with k hk hk₁ hk₂ hk₃
      rw [hk, hk₁, hk₂, hk₃]
      exact congrFun (inducedRepresentationCongr_inducedRepresentation ℏ L e g f) k)

/-- At almost every momentum `k`, the induced equivalence applies the spin equivalence `e` to the
spin state of the wave function at `k`. -/
lemma coeFn_inducedUnitaryRepresentationCongr (f : Lp E 2 μ) :
    inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f =ᵐ[μ]
      inducedRepresentationCongr ℏ L e f :=
  ContinuousLinearMap.coeFn_compLp' _ f

/-- The induced equivalence commutes with every Poincaré transformation `g`. Here `e` is a unitary
equivalence of the spin representations `D` and `D'`. Mapping the spin states of a state by `e` and
then transforming it by `g` gives the same as transforming it by `g` and then mapping its spin
states. -/
lemma inducedUnitaryRepresentationCongr_inducedUnitaryRepresentation (g : ISL2C)
    (f : Lp E 2 μ) :
    inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f) =
      inducedUnitaryRepresentation ℏ L hL D' hD₂ hD₂' μ g
        (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ).toIntertwiningMap g f

/-- The inverse of the induced equivalence is induced by the inverse spin equivalence. -/
lemma inducedUnitaryRepresentationCongr_symm (he' : ∀ v, ‖e.symm v‖ = ‖v‖) :
    (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ).symm =
      inducedUnitaryRepresentationCongr ℏ L hL e.symm he' hD₂ hD₂' hD hD' μ := rfl

/-!

## B. Unitarity

-/

/-- Mapping the spin states by a unitary spin equivalence keeps the norm of each one-particle
state. -/
lemma norm_inducedUnitaryRepresentationCongr (f : Lp E 2 μ) :
    ‖inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f‖ = ‖f‖ := by
  refine Lp.norm_eq_norm_of_ae_eq ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f]
    with k hk
  rw [hk, inducedRepresentationCongr_apply, he]

/-- Mapping the spin states by a unitary spin equivalence keeps the inner product of any two
one-particle states. So both descriptions give the same transition amplitudes, and the same
probabilities. -/
lemma inner_inducedUnitaryRepresentationCongr (f f' : Lp E 2 μ) :
    inner ℂ (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f)
        (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f') = inner ℂ f f' :=
  (⟨(inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ).toLinearMap,
    norm_inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ⟩ :
      Lp E 2 μ →ₗᵢ[ℂ] Lp E' 2 μ).inner_map_map f f'

/-!

## C. Composition and changes of standard transformations

-/

/-- The identity spin equivalence induces the identity of the one-particle Hilbert space. -/
@[simp]
lemma inducedUnitaryRepresentationCongr_refl :
    inducedUnitaryRepresentationCongr ℏ L hL (Representation.Equiv.refl D) (fun _ => rfl)
      hD hD' hD hD' μ = Representation.Equiv.refl _ := by
  refine Representation.Equiv.ext (funext fun f => Lp.ext ?_)
  filter_upwards [coeFn_inducedUnitaryRepresentationCongr ℏ L hL (Representation.Equiv.refl D)
    (fun _ => rfl) hD hD' hD hD' μ f] with k hk
  rw [hk, inducedRepresentationCongr_refl, Representation.Equiv.refl_apply,
    Representation.Equiv.refl_apply]

/-- Mapping the spin states by two unitary spin equivalences in turn is the same as mapping them by
the composite spin equivalence. Here `e` is a unitary equivalence of the spin representations `D`
and `D'`, and `e'` one of `D'` and a third continuous unitary spin representation `D''`. -/
lemma inducedUnitaryRepresentationCongr_trans
    {D'' : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E''}
    (e' : D'.Equiv D'') (he' : ∀ v, ‖e' v‖ = ‖v‖)
    (hD₃ : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E'' => D'' x.1 x.2)
    (hD₃' : ∀ W v, ‖D'' W v‖ = ‖v‖) :
    (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ).trans
        (inducedUnitaryRepresentationCongr ℏ L hL e' he' hD₂ hD₂' hD₃ hD₃' μ) =
      inducedUnitaryRepresentationCongr ℏ L hL (e.trans e') (fun v => (he' _).trans (he v))
        hD hD' hD₃ hD₃' μ := by
  refine Representation.Equiv.ext (funext fun f => Lp.ext ?_)
  rw [Representation.Equiv.trans_apply]
  filter_upwards [coeFn_inducedUnitaryRepresentationCongr ℏ L hL e' he' hD₂ hD₂' hD₃ hD₃' μ
      (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f),
    coeFn_inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f,
    coeFn_inducedUnitaryRepresentationCongr ℏ L hL (e.trans e') (fun v => (he' _).trans (he v))
      hD hD' hD₃ hD₃' μ f] with k hk hk' hk''
  rw [hk, hk'', inducedRepresentationCongr_apply, inducedRepresentationCongr_apply, hk',
    inducedRepresentationCongr_apply, Representation.Equiv.trans_apply]

/-- Mapping the spin states by a unitary spin equivalence `e` commutes with changing the standard
Lorentz transformations from `L` to `L'`. Both choices depend measurably on the four-momentum. The
change turns the spin at each momentum by a little-group element, and `e` commutes with the little
group. -/
lemma inducedUnitaryRepresentationEquiv_trans_inducedUnitaryRepresentationCongr
    (L' : StandardLorentzTransformation q) (hL' : Measurable fun p => (L' p).1) :
    (inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL').trans
        (inducedUnitaryRepresentationCongr ℏ L' hL' e he hD hD' hD₂ hD₂' μ) =
      (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ).trans
        (inducedUnitaryRepresentationEquiv ℏ L hL D' hD₂ hD₂' μ L' hL') := by
  refine Representation.Equiv.ext (funext fun f => Lp.ext ?_)
  rw [Representation.Equiv.trans_apply, Representation.Equiv.trans_apply]
  filter_upwards [coeFn_inducedUnitaryRepresentationCongr ℏ L' hL' e he hD hD' hD₂ hD₂' μ
      (inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f),
    coeFn_inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f,
    coeFn_inducedUnitaryRepresentationEquiv ℏ L hL D' hD₂ hD₂' μ L' hL'
      (inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f),
    inducedRepresentationEquiv_ae_eq ℏ L D' L'
      (coeFn_inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ f)]
    with k hk hk₁ hk₂ hk₃
  rw [hk, hk₂, hk₃, inducedRepresentationCongr_apply, hk₁]
  exact congrFun (congrArg (fun φ => ⇑φ f)
    (inducedRepresentationEquiv_trans_inducedRepresentationCongr ℏ L e L')) k

end Lorentz.ISL2C
