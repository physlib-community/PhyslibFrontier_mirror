/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
public import Mathlib.MeasureTheory.Function.L2Space
/-!

# The induced unitary representation on the one-particle Hilbert space

## i. Overview

The states of a single relativistic particle are its square-integrable wave functions on a
momentum orbit. A wave function gives a vector of the spin space at each four-momentum of the
orbit. The integral of its squared length uses a Lorentz-invariant measure `μ` on the orbit. On a
massive orbit this is `Lorentz.Vector.massiveOrbitMeasure`, the measure `d³p / (2 p⁰)`. On a
massless orbit it is `Lorentz.Vector.masslessOrbitMeasure`. Two wave functions that agree at almost
every momentum describe the same state. So the one-particle Hilbert space is `Lp E 2 μ`, with `E`
the spin space.

Wigner's induced representation `Lorentz.ISL2C.inducedRepresentation` acts on all wave functions.
In this module it acts on the Hilbert space. Three conditions are needed. The matrices of the
standard Lorentz transformations must depend measurably on the four-momentum. This holds for the
explicit choices `Lorentz.ISL2C.standardBoost` and `Lorentz.ISL2C.lightFrontBoost`. The spin
representation of the little group must be continuous. It must also be unitary, so that it keeps
the length of each spin vector. Then a Poincaré transformation keeps the norm of every wave
function. So it also keeps the inner product of any two wave functions, the transition amplitude
between the two states. This makes the induced representation unitary.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentation` : the induced representation on the
  one-particle Hilbert space.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentation` : at almost every momentum, it acts by the
  induced representation.
- `Lorentz.ISL2C.norm_inducedUnitaryRepresentation` : it keeps the norm of each state.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentation` : it keeps transition amplitudes.

## iii. Table of contents

- A. The representation on square-integrable wave functions
- B. Unitarity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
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
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ℏ : ℝ) (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1)
  (D : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  (μ : Measure (MulAction.orbit (restricted 3) q))
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]

/-!

## A. The representation on square-integrable wave functions

-/

/-- Wigner's induced representation of `ISL(2, ℂ)` on the one-particle Hilbert space. This is
Wigner, 1939, section 6, and Bekaert and Boulanger, sections 3.1 and 3.2. The states are the
square-integrable wave functions on the orbit of the reference momentum `q`, for the
Lorentz-invariant measure `μ`. Here `ℏ` is the reduced Planck constant. The matrices of the
standard Lorentz transformations `L` depend measurably on the four-momentum. The spin
representation `D` of the lifted little group of `q` is continuous and unitary. A Poincaré
transformation acts on a state by `Lorentz.ISL2C.inducedRepresentation`, applied to any wave
function of the state. The result is square integrable, and does not depend on which wave function
of the state is used. -/
def inducedUnitaryRepresentation : Representation ℂ ISL2C (Lp E 2 μ) where
  toFun g :=
    { toFun f := (memLp_inducedRepresentation ℏ L hL D hD hD' g (Lp.memLp f)).toLp
          (inducedRepresentation ℏ L D g f)
      map_add' f f' := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [inducedRepresentation_ae_eq ℏ L D g (Lp.coeFn_add f f')] with k hk
        rw [hk, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [inducedRepresentation_ae_eq ℏ L D g (Lp.coeFn_smul a f)] with k hk
        rw [hk, map_smul] }
  map_one' := LinearMap.ext fun f =>
    (MemLp.toLp_congr (memLp_inducedRepresentation ℏ L hL D hD hD' 1 (Lp.memLp f)) (Lp.memLp f)
      (ae_of_all _ fun k =>
      congrFun (LinearMap.congr_fun (map_one (inducedRepresentation ℏ L D)) f) k)).trans
      (Lp.toLp_coeFn f _)
  map_mul' g h := LinearMap.ext fun f => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [inducedRepresentation_ae_eq ℏ L D g
      (MemLp.coeFn_toLp (memLp_inducedRepresentation ℏ L hL D hD hD' h (Lp.memLp f)))] with k hk
    rw [hk, map_mul]
    rfl

/-- The transformed state is the class of the transformed wave function. -/
lemma inducedUnitaryRepresentation_apply (g : ISL2C) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f =
      (memLp_inducedRepresentation ℏ L hL D hD hD' g (Lp.memLp f)).toLp
        (inducedRepresentation ℏ L D g f) := rfl

/-- At almost every momentum, the transformed state is given by the induced representation
`Lorentz.ISL2C.inducedRepresentation` of the wave function. -/
lemma coeFn_inducedUnitaryRepresentation (g : ISL2C) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f =ᵐ[μ] inducedRepresentation ℏ L D g f :=
  MemLp.coeFn_toLp (memLp_inducedRepresentation ℏ L hL D hD hD' g (Lp.memLp f))

/-- A translation by `a` multiplies the wave function at almost every momentum `k` by the
plane-wave phase `exp(i ⟪k, a⟫ₘ / ℏ)`, with `ℏ` the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentation_ofTranslation (a : SpaceTime 3) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f =ᵐ[μ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k := by
  have h := coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f
  filter_upwards [h] with k hk
  rw [hk, inducedRepresentation_ofTranslation_apply]

/-!

## B. Unitarity

-/

/-- Every Poincaré transformation `g` keeps the norm of each one-particle state. So the total
probability of finding the particle at some momentum does not change. -/
lemma norm_inducedUnitaryRepresentation (g : ISL2C) (f : Lp E 2 μ) :
    ‖inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f‖ = ‖f‖ := by
  rw [inducedUnitaryRepresentation_apply, Lp.norm_toLp,
    eLpNorm_inducedRepresentation ℏ L hL D hD hD' g (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- Every Poincaré transformation `g` keeps the inner product of any two one-particle states. So
the transition amplitudes between states, and the probabilities computed from them, are the same
for all inertial observers. So the representation is unitary, as quantum mechanics requires of a
symmetry. -/
lemma inner_inducedUnitaryRepresentation (g : ISL2C) (f f' : Lp E 2 μ) :
    inner ℂ (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f)
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f') = inner ℂ f f' :=
  (⟨inducedUnitaryRepresentation ℏ L hL D hD hD' μ g,
    norm_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g⟩ :
      Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ).inner_map_map f f'

end Lorentz.ISL2C
