/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
/-!

# Independence of the one-particle Hilbert space from the standard transformations

## i. Overview

Wigner's one-particle Hilbert space, with its unitary representation
`Lorentz.ISL2C.inducedUnitaryRepresentation`, is built from a choice of standard Lorentz
transformations `L`. They take the reference momentum to each momentum of the orbit. Another
choice `L'` gives another description of the same particle. The two choices differ at each
momentum `k` by a turn of the spin frame, the lifted little-group element `(L' k)⁻¹ * L k`.

On wave functions this change of description is `Lorentz.ISL2C.inducedRepresentationEquiv`. It
turns the spin at each momentum by the spin representation of that little-group element. In this
module it acts on the Hilbert spaces of square-integrable wave functions. Both choices must depend
measurably on the four-momentum. The result, `Lorentz.ISL2C.inducedUnitaryRepresentationEquiv`,
is an equivalence of the two unitary representations. It also keeps the norm of every state and
the inner product of any two. So the physics, every transition probability included, does not
depend on the choice of standard transformations. For example, on a massive orbit the pure boosts
`Lorentz.ISL2C.standardBoost` may be replaced by any other measurable choice.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationEquiv` : the unitary induced representations of two
  measurable choices of standard transformations are equivalent.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationEquiv` : at almost every momentum, it turns
  the spin frame.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationEquiv` : it keeps transition amplitudes.
- `Lorentz.ISL2C.inducedUnitaryRepresentationEquiv_trans` : these equivalences compose.

## iii. Table of contents

- A. The equivalence of the one-particle Hilbert spaces
- B. Unitarity
- C. Composition of changes of standard transformations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation built from the standard
  Lorentz transformations. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>.
  [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the remark on the Poincaré-invariant scalar product with the invariant
  measure on the mass shell.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, pp. 184–193, the reduction of the unitary representations of the
  inhomogeneous Lorentz group to representations of the little group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/184>.
  [ref: wigner_1939]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ℏ : ℝ) (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1)
  (D : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  (μ : Measure (MulAction.orbit (restricted 3) q))
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]
  (L' : StandardLorentzTransformation q) (hL' : Measurable fun p => (L' p).1)

/-!

## A. The equivalence of the one-particle Hilbert spaces

-/

/-- The one-particle Hilbert spaces built from two choices `L` and `L'` of standard Lorentz
transformations carry equivalent unitary representations of `ISL(2, ℂ)`. Here `ℏ` is the reduced
Planck constant and `μ` is a Lorentz-invariant measure on the orbit. The matrices of both
choices depend measurably on the four-momentum. The spin representation `D` of the lifted little
group is continuous and unitary. The equivalence acts on a state by
`Lorentz.ISL2C.inducedRepresentationEquiv`, applied to any wave function of the state. It turns
the spin at each momentum `k` by `D ((L' k)⁻¹ * L k)`. -/
def inducedUnitaryRepresentationEquiv :
    (inducedUnitaryRepresentation ℏ L hL D hD hD' μ).Equiv
      (inducedUnitaryRepresentation ℏ L' hL' D hD hD' μ) :=
  Representation.Equiv.mk
    { toFun f := (memLp_inducedRepresentationEquiv ℏ L hL D hD hD' L' hL' (Lp.memLp f)).toLp
          (inducedRepresentationEquiv ℏ L D L' f)
      invFun f := (memLp_inducedRepresentationEquiv ℏ L' hL' D hD hD' L hL (Lp.memLp f)).toLp
          (inducedRepresentationEquiv ℏ L' D L f)
      map_add' f f' := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [inducedRepresentationEquiv_ae_eq ℏ L D L' (Lp.coeFn_add f f')] with k hk
        rw [hk, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [inducedRepresentationEquiv_ae_eq ℏ L D L' (Lp.coeFn_smul a f)] with k hk
        rw [hk, map_smul]
      left_inv f := by
        refine (MemLp.toLp_congr _ (Lp.memLp f) ?_).trans (Lp.toLp_coeFn f _)
        filter_upwards [inducedRepresentationEquiv_ae_eq ℏ L' D L (MemLp.coeFn_toLp
          (memLp_inducedRepresentationEquiv ℏ L hL D hD hD' L' hL' (Lp.memLp f)))] with k hk
        rw [hk]
        exact congrFun ((inducedRepresentationEquiv ℏ L D L').symm_apply_apply f) k
      right_inv f := by
        refine (MemLp.toLp_congr _ (Lp.memLp f) ?_).trans (Lp.toLp_coeFn f _)
        filter_upwards [inducedRepresentationEquiv_ae_eq ℏ L D L' (MemLp.coeFn_toLp
          (memLp_inducedRepresentationEquiv ℏ L' hL' D hD hD' L hL (Lp.memLp f)))] with k hk
        rw [hk]
        exact congrFun ((inducedRepresentationEquiv ℏ L' D L).symm_apply_apply f) k }
    (fun g => by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        inducedUnitaryRepresentation_apply]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [inducedRepresentationEquiv_ae_eq ℏ L D L' (MemLp.coeFn_toLp
          (memLp_inducedRepresentation ℏ L hL D hD hD' g (Lp.memLp f))),
        inducedRepresentation_ae_eq ℏ L' D g (MemLp.coeFn_toLp
          (memLp_inducedRepresentationEquiv ℏ L hL D hD hD' L' hL' (Lp.memLp f)))] with k hk hk'
      rw [hk, hk']
      exact congrFun (Representation.IntertwiningMap.isIntertwining _ _
        (inducedRepresentationEquiv ℏ L D L').toIntertwiningMap g f) k)

/-- The state in the second description is the class of the wave function with its spin frame
turned. -/
lemma inducedUnitaryRepresentationEquiv_apply (f : Lp E 2 μ) :
    inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f =
      (memLp_inducedRepresentationEquiv ℏ L hL D hD hD' L' hL' (Lp.memLp f)).toLp
        (inducedRepresentationEquiv ℏ L D L' f) := rfl

/-- At almost every momentum `k`, the state in the second description is the wave function with
its spin turned by `Lorentz.ISL2C.inducedRepresentationEquiv`. -/
lemma coeFn_inducedUnitaryRepresentationEquiv (f : Lp E 2 μ) :
    inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f =ᵐ[μ]
      inducedRepresentationEquiv ℏ L D L' f :=
  MemLp.coeFn_toLp (memLp_inducedRepresentationEquiv ℏ L hL D hD hD' L' hL' (Lp.memLp f))

/-- Going back from the choice `L'` of standard Lorentz transformations to the choice `L` undoes
the change of description. The inverse equivalence is the one for the two choices swapped. -/
lemma inducedUnitaryRepresentationEquiv_symm :
    (inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL').symm =
      inducedUnitaryRepresentationEquiv ℏ L' hL' D hD hD' μ L hL := rfl

/-!

## B. Unitarity

-/

/-- Changing the standard Lorentz transformations keeps the norm of each one-particle state. -/
lemma norm_inducedUnitaryRepresentationEquiv (f : Lp E 2 μ) :
    ‖inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f‖ = ‖f‖ := by
  rw [inducedUnitaryRepresentationEquiv_apply, Lp.norm_toLp,
    eLpNorm_inducedRepresentationEquiv ℏ L hL D hD hD' L' hL' (Lp.aestronglyMeasurable f),
    Lp.norm_def]

/-- Changing the standard Lorentz transformations keeps the inner product of any two
one-particle states. So both descriptions give the same transition amplitudes, and the same
probabilities. -/
lemma inner_inducedUnitaryRepresentationEquiv (f f' : Lp E 2 μ) :
    inner ℂ (inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f)
        (inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f') = inner ℂ f f' :=
  (⟨(inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL').toLinearMap,
    norm_inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL'⟩ :
      Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ).inner_map_map f f'

/-!

## C. Composition of changes of standard transformations

-/

/-- Comparing a choice of standard Lorentz transformations with itself turns no spin frame. The
equivalence is the identity of the one-particle Hilbert space. -/
@[simp]
lemma inducedUnitaryRepresentationEquiv_self :
    inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L hL = Representation.Equiv.refl _ := by
  refine Representation.Equiv.ext (funext fun f => ?_)
  rw [inducedUnitaryRepresentationEquiv_apply]
  exact (MemLp.toLp_congr _ (Lp.memLp f) (ae_of_all _ fun k =>
    inducedRepresentationEquiv_apply_of_apply_eq ℏ L D L f rfl)).trans (Lp.toLp_coeFn f _)

/-- Changing the standard Lorentz transformations from `L` to `L'` and then from `L'` to `L''` is
the same as changing them from `L` to `L''` directly. The turns of the spin frame at each momentum
compose. -/
lemma inducedUnitaryRepresentationEquiv_trans (L'' : StandardLorentzTransformation q)
    (hL'' : Measurable fun p => (L'' p).1) :
    (inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL').trans
        (inducedUnitaryRepresentationEquiv ℏ L' hL' D hD hD' μ L'' hL'') =
      inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L'' hL'' := by
  refine Representation.Equiv.ext (funext fun f => ?_)
  rw [Representation.Equiv.trans_apply,
    inducedUnitaryRepresentationEquiv_apply ℏ L' hL' D hD hD' μ L'' hL'',
    inducedUnitaryRepresentationEquiv_apply ℏ L hL D hD hD' μ L'' hL'']
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [inducedRepresentationEquiv_ae_eq ℏ L' D L''
    (coeFn_inducedUnitaryRepresentationEquiv ℏ L hL D hD hD' μ L' hL' f)] with k hk
  rw [hk]
  exact L.representation_inv_mul_apply_inv_mul_apply L' L'' D k.2 (f k)

end Lorentz.ISL2C
