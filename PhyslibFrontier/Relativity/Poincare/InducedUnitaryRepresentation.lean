/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
public import Mathlib.MeasureTheory.Function.L2Space
public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.L2Space
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhyslibFrontier.Mathematics.ForMathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit
public import PhyslibFrontier.Relativity.SL2C.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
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
between the two states. This makes the induced representation unitary. A Poincaré transformation
also keeps the moments of a state, the integrals of a power of `‖k‖` times the length of its wave
function. So the states with finite moments form a subspace carried into itself by the action.
Likewise a Poincaré transformation carries a state whose wave function vanishes beyond some
Euclidean norm of the four-momentum to another such state.

A translation by the four-vector `a` multiplies the wave function at the four-momentum `k` by the
phase `Circle.exp (⟪k, a⟫ₘ / ℏ)`, the complex number `e^{I ⟪k, a⟫ₘ / ℏ}`. Here `I` is the
imaginary unit and `ℏ` the reduced Planck constant. This action is continuous in `a`. A small
translation changes each state only a little. So the translations along a fixed four-vector form a
strongly continuous one-parameter unitary group. In Stone's theorem the generator of such a group
is `-I` times its rate of change at zero. Here the generator multiplies the wave function by
`⟪k, a⟫ₘ / ℏ`. This is the four-momentum along `a`, in units of `ℏ`. It applies to every state
whose wave function stays square integrable after this multiplication.

The translated state also depends continuously on the translation and the state together. For
spin zero, a Lorentz transformation just composes the wave function with the Lorentz
transformation of the momenta. This depends continuously on the lift of the Lorentz transformation
in `SL(2, ℂ)` too, provided every four-momentum has a neighbourhood of finite measure. So the
spin-zero representation is strongly continuous on the whole Poincaré group. A small Poincaré
transformation changes each state only a little. Every element of `ISL(2, ℂ)` is a translation
after a Lorentz transformation, so the continuity is first stated in terms of these two parts.
Wigner's classification is a classification of such continuous representations.

This strong continuity also holds whenever the little group acts trivially on the spin space,
not only for spin zero. For nonzero spin, a Lorentz transformation also turns the spin at each
momentum by the Wigner element. Suppose the standard Lorentz transformations depend continuously
on the four-momentum along the orbit, at almost every four-momentum. Then a Lorentz transformation
close to the identity turns the spin at almost every momentum only a little. Together with the
relabelling of the momenta, this makes the representation strongly continuous for any continuous
unitary spin representation. The standard
boosts are continuous on the whole massive orbit. The light-front boosts are continuous on the
massless orbit away from the ray along the negative z axis, which has measure zero.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentation` : the induced representation on the
  one-particle Hilbert space.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentation` : at almost every momentum, it acts by the
  induced representation.
- `Lorentz.ISL2C.norm_inducedUnitaryRepresentation` : it keeps the norm of each state.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentation` : it keeps transition amplitudes.
- `Lorentz.ISL2C.integrable_pow_mul_norm_inducedUnitaryRepresentation` : it keeps the moments
  of each state.
- `Lorentz.ISL2C.inducedUnitaryRepresentation_ae_eq_zero_of_lt_norm` : it keeps the states of
  bounded four-momentum.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentation_ofTranslation` : translations act
  continuously on each state.
- `Lorentz.ISL2C.hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul_zero` : the
  translations along a four-vector are generated by the four-momentum.
- `Lorentz.ISL2C.hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul` : the rate of change
  of the translated state at every translation parameter.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentation_ofTranslation_apply` : the translated
  state depends continuously on the translation and the state together.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentation_trivial_ofTranslation_mul_ofSL2C` : for
  spin zero, the representation is strongly continuous.
- `Lorentz.ISL2C.tendsto_inducedUnitaryRepresentation_ofSL2C_one` : for any spin, a Lorentz
  transformation close to the identity changes each state only a little.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C` : for any
  spin, the representation is strongly continuous.

- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentation_apply` : joint continuity in the
  element of the Poincaré cover and the state for almost everywhere continuous standard
  transformations and a locally finite orbit measure.

## iii. Table of contents

- A. The representation on square-integrable wave functions
- B. Unitarity
- C. Translations and the four-momentum
- D. Strong continuity for spin zero
- E. Strong continuity for any spin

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
* Wikipedia, Stone's theorem on one-parameter unitary groups, section Formal statement, strongly
  continuous one-parameter unitary groups and their generators.
  <https://en.wikipedia.org/wiki/Stone%27s_theorem_on_one-parameter_unitary_groups#Formal_statement>
  [ref: wikipedia_stone_theorem]
* Wikipedia contributors, Unitary representation, section Formal definitions, strongly continuous
  unitary representations of a topological group.
  <https://en.wikipedia.org/wiki/Unitary_representation#Formal_definitions>.
  [ref: wikipedia_unitary_representation]
* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (Stone's theorem). [ref: Reed1972]
* B. C. Hall, Quantum Theory for Mathematicians, Theorem 10.15 (Stone's theorem).
  [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, theorem on p. 173 (announcement of Stone's theorem).
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1930-02-15_16_2/page/173>.
  [ref: stone_1930]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory Filter Topology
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

/-- A translation by the four-vector `a` multiplies the wave function at almost every momentum `k`
by the plane-wave phase `Circle.exp (⟪k, a⟫ₘ / ℏ)`, with `ℏ` the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentation_ofTranslation (a : SpaceTime 3) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f =ᵐ[μ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k := by
  have h := coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f
  filter_upwards [h] with k hk
  rw [hk, inducedRepresentation_ofTranslation_apply]

/-- Every Poincaré transformation `g` keeps the moments of a one-particle state `f`. Here `k` is
the four-momentum on the orbit, `‖k‖` its Euclidean norm and `n` a natural number. If `‖k‖ ^ n`
times the norm of the wave function of `f` is integrable, so is `‖k‖ ^ n` times the norm of the
wave function of the transformed state. -/
lemma integrable_pow_mul_norm_inducedUnitaryRepresentation (g : ISL2C) (f : Lp E 2 μ) {n : ℕ}
    (hf : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ ^ n * ‖f k‖) μ) :
    Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Vector 3)‖ ^ n * ‖inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f k‖) μ :=
  (integrable_pow_mul_norm_inducedRepresentation ℏ L hL D hD hD' g (Lp.aestronglyMeasurable f)
    hf).congr ((coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f).mono
      fun k hk => by beta_reduce; rw [hk])

/-- Every Poincaré transformation keeps a state of bounded four-momentum bounded, with the bound
multiplied by the operator norm of its Lorentz transformation on four-vectors. -/
lemma inducedUnitaryRepresentation_ae_eq_zero_of_lt_norm (g : ISL2C) (r : ℝ) (f : Lp E 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, r < ‖(k : Vector 3)‖ → f k = 0) :
    ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ,
      ‖Vector.actionCLM (toLorentzGroup g.lorentz)‖ * r < ‖(k : Vector 3)‖ →
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f k = 0 := by
  set C := ‖Vector.actionCLM (toLorentzGroup g.lorentz)‖
  filter_upwards [(measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz)
      μ).quasiMeasurePreserving.ae hf,
    coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f] with k hk hU hlt
  rw [hU, inducedRepresentation_apply_eq_zero_iff]
  refine hk (lt_of_mul_lt_mul_left (hlt.trans_le ?_) (norm_nonneg _))
  conv_lhs => rw [← toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k,
    ← Vector.actionCLM_apply]
  exact (Vector.actionCLM (toLorentzGroup g.lorentz)).le_opNorm _

/-!

## B. Unitarity

-/

/-- Every Poincaré transformation `g` keeps the norm of each one-particle state. So the total
probability of finding the particle at some momentum does not change. -/
lemma norm_inducedUnitaryRepresentation (g : ISL2C) (f : Lp E 2 μ) :
    ‖inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f‖ = ‖f‖ := by
  rw [inducedUnitaryRepresentation_apply, Lp.norm_toLp,
    eLpNorm_inducedRepresentation ℏ L hL D hD hD' g (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- A lifted Poincaré transformation preserves the distance between one-particle states. -/
lemma isometry_inducedUnitaryRepresentation (g : ISL2C) :
    Isometry (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g) :=
  (⟨inducedUnitaryRepresentation ℏ L hL D hD hD' μ g,
    norm_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g⟩ : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ).isometry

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

/-!

## C. Translations and the four-momentum

-/

/-- The squared distance between the translates of a state `f` by the four-vectors `a` and `b` is
an integral over the four-momenta `k`. The integrand is the squared difference of the two
plane-wave phases at `k`, times the probability density `‖f k‖ ^ 2` of the wave function. -/
lemma norm_inducedUnitaryRepresentation_ofTranslation_sub_sq (a b : SpaceTime 3)
    (f : Lp E 2 μ) :
    ‖inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f -
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation b) f‖ ^ 2 =
      ∫ k, ‖(Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) -
        Circle.exp (⟪(k : Vector 3), b⟫ₘ / ℏ)‖ ^ 2 * ‖f k‖ ^ 2 ∂μ := by
  rw [L2.norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (inducedUnitaryRepresentation ℏ L hL D hD hD' μ
    (ofTranslation a) f) (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation b) f),
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL D hD hD' μ a f,
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL D hD hD' μ b f] with k hk ha hb
  rw [hk, Pi.sub_apply, ha, hb, ← sub_smul, norm_smul, mul_pow]

/-- The translations act continuously on each one-particle state `f`. So a small translation
changes the state only a little. -/
lemma continuous_inducedUnitaryRepresentation_ofTranslation (f : Lp E 2 μ) :
    Continuous fun a : SpaceTime 3 =>
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hf : Integrable (fun k => ‖f k‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hcont : Continuous fun a : SpaceTime 3 => ∫ k, ‖(Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) -
      Circle.exp (⟪(k : Vector 3), b⟫ₘ / ℏ)‖ ^ 2 * ‖f k‖ ^ 2 ∂μ := by
    refine continuous_of_dominated (bound := fun k => 4 * ‖f k‖ ^ 2) (fun a => ?_)
      (fun a => ae_of_all _ fun k => ?_) (hf.const_mul 4) (ae_of_all _ fun k => ?_)
    · refine (Continuous.aestronglyMeasurable ?_).mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)
      fun_prop
    · have h1 := norm_sub_le (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ)
        (Circle.exp (⟪(k : Vector 3), b⟫ₘ / ℏ))
      simp only [Circle.norm_coe] at h1
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      nlinarith [norm_nonneg ((Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) -
        Circle.exp (⟪(k : Vector 3), b⟫ₘ / ℏ))]
    · fun_prop
  have h := (hcont.tendsto b).sqrt
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, integral_zero, Real.sqrt_zero] at h
  refine h.congr fun a => ?_
  rw [← norm_inducedUnitaryRepresentation_ofTranslation_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The state `x.2` translated by the four-vector `x.1` depends continuously on `x.1` and `x.2`
together. -/
lemma continuous_inducedUnitaryRepresentation_ofTranslation_apply :
    Continuous fun x : SpaceTime 3 × Lp E 2 μ =>
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation x.1) x.2 := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1 (fun a => ?_)
    (fun f => continuous_inducedUnitaryRepresentation_ofTranslation ℏ L hL D hD hD' μ f)
  exact (isometry_inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a)).lipschitzWith

/-- The squared distance between the difference quotient of the state `f` translated by `t • a`
and `I / ℏ` times the state `⟪k, a⟫ₘ f` is an integral over the four-momenta `k`. Here `a` is a
four-vector, `t` a real parameter, `I` the imaginary unit and `ℏ` the reduced Planck constant.
Write `θ` for `⟪k, a⟫ₘ / ℏ`. The integrand is the squared distance between the difference quotient
`t⁻¹ * (Circle.exp (t * θ) - 1)` of the phase and its limit `I * θ`, times the probability density
`‖f k‖ ^ 2`. -/
lemma norm_inv_smul_inducedUnitaryRepresentation_ofTranslation_smul_sub_sq (a : SpaceTime 3)
    (f : Lp E 2 μ) (hf : MemLp (fun k : MulAction.orbit (restricted 3) q =>
      (⟪(k : Vector 3), a⟫ₘ : ℂ) • f k) 2 μ) (t : ℝ) :
    ‖t⁻¹ • (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t • a)) f - f) -
        (Complex.I / ℏ) • hf.toLp _‖ ^ 2 =
      ∫ k, ‖(t : ℂ)⁻¹ * ((Circle.exp (t * (⟪(k : Vector 3), a⟫ₘ / ℏ)) : ℂ) - 1) -
        Complex.I * (⟪(k : Vector 3), a⟫ₘ / ℏ : ℝ)‖ ^ 2 * ‖f k‖ ^ 2 ∂μ := by
  rw [L2.norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  set A := inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t • a)) f
  filter_upwards [Lp.coeFn_sub (t⁻¹ • (A - f)) ((Complex.I / ℏ) • hf.toLp _),
    Lp.coeFn_smul t⁻¹ (A - f), Lp.coeFn_sub A f,
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL D hD hD' μ _ f,
    Lp.coeFn_smul (Complex.I / ℏ) (hf.toLp _), hf.coeFn_toLp] with k h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, Pi.smul_apply, h6,
    ← mul_pow, ← norm_smul, map_smul, smul_eq_mul, mul_div_assoc, ← Complex.coe_smul]
  congr 2
  push_cast
  module

/-- The translations along the four-vector `a` are generated by the four-momentum. The wave
function `f` multiplied by `⟪k, a⟫ₘ` at each four-momentum `k` is assumed square integrable. Then
the translation by `t • a` changes the state at `t = 0` at the rate `I / ℏ` times that multiplied
state. Here `t` is a real parameter, `I` the imaginary unit and `ℏ` the reduced Planck
constant. -/
lemma hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul_zero (a : SpaceTime 3)
    (f : Lp E 2 μ)
    (hf : MemLp (fun k : MulAction.orbit (restricted 3) q =>
      (⟪(k : Vector 3), a⟫ₘ : ℂ) • f k) 2 μ) :
    HasDerivAt (fun t : ℝ =>
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t • a)) f)
      ((Complex.I / ℏ) • hf.toLp _) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hbound : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      4 * (⟪(k : Vector 3), a⟫ₘ / ℏ) ^ 2 * ‖f k‖ ^ 2) μ := by
    refine (hf2.const_mul (4 * (ℏ ^ 2)⁻¹)).congr (ae_of_all _ fun k => ?_)
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    ring
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[≠] (0 : ℝ))
    (F := fun t k => ‖(t : ℂ)⁻¹ * ((Circle.exp (t * (⟪(k : Vector 3), a⟫ₘ / ℏ)) : ℂ) - 1) -
        Complex.I * (⟪(k : Vector 3), a⟫ₘ / ℏ : ℝ)‖ ^ 2 * ‖f k‖ ^ 2) (f := fun _ => 0) _
    (Eventually.of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Lp.aestronglyMeasurable f).norm.pow 2))
    (Eventually.of_forall fun t => ae_of_all _ fun k => ?_) hbound
    (ae_of_all _ fun k => ?_)
  · have h := hlim.sqrt
    rw [integral_zero, Real.sqrt_zero] at h
    refine h.congr fun t => ?_
    rw [zero_add, zero_smul, ofTranslation_zero, map_one, one_apply_eq_self,
      ← norm_inv_smul_inducedUnitaryRepresentation_ofTranslation_smul_sub_sq, Real.sqrt_sq
      (norm_nonneg _)]
  · set θ := ⟪(k : Vector 3), a⟫ₘ / ℏ
    have h := Circle.norm_inv_mul_coe_exp_mul_sub_one_sub_le t θ
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith [norm_nonneg ((t : ℂ)⁻¹ * ((Circle.exp (t * θ) : ℂ) - 1) - Complex.I * θ),
      abs_nonneg θ, sq_abs θ]
  · have h := (((Circle.tendsto_inv_mul_coe_exp_mul_sub_one (⟪(k : Vector 3), a⟫ₘ / ℏ)).sub_const
      (Complex.I * (⟪(k : Vector 3), a⟫ₘ / ℏ : ℝ))).norm.pow 2).mul_const (‖f k‖ ^ 2)
    simpa using h

/-- At every translation parameter `t₀`, the state `f` translated by `t • a` changes at the rate
`I / ℏ` times the translate by `t₀ • a` of the state `⟪k, a⟫ₘ f`, assumed square integrable.
Here `a` is a four-vector, `t` a real translation parameter, `k` the four-momentum, `I` the
imaginary unit and `ℏ` the reduced Planck constant. -/
lemma hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul (a : SpaceTime 3)
    (f : Lp E 2 μ)
    (hf : MemLp (fun k : MulAction.orbit (restricted 3) q =>
      (⟪(k : Vector 3), a⟫ₘ : ℂ) • f k) 2 μ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ =>
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t • a)) f)
      ((Complex.I / ℏ) •
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t₀ • a)) (hf.toLp _))
      t₀ := by
  have h0 :=
    hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul_zero ℏ L hL D hD hD' μ a f hf
  rw [← sub_self t₀] at h0
  have h := ((⟨inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t₀ • a)),
    norm_inducedUnitaryRepresentation ℏ L hL D hD hD' μ _⟩ : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)
    |>.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀
    (h0.comp_sub_const t₀ t₀)
  convert h using 1
  · funext t
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk]
    rw [← mul_apply_eq_comp, ← map_mul, ← ofTranslation_add, ← add_smul, add_sub_cancel]
  · simp


/-!

## D. Strong continuity for spin zero

-/

/-- Suppose the little group acts trivially on the spin space, as for spin zero. Then a pure
Lorentz transformation with lift `A` composes the state with the measure-preserving map
`k ↦ toRestrictedLorentzGroup A⁻¹ • k` of the orbit. -/
lemma inducedUnitaryRepresentation_trivial_ofSL2C (A : SL(2, ℂ)) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
      (fun _ _ => rfl) μ (ofSL2C A) f =
      Lp.compMeasurePreserving (fun k => toRestrictedLorentzGroup A⁻¹ • k)
        (measurePreserving_smul _ μ) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E)
      continuous_snd (fun _ _ => rfl) μ (ofSL2C A) f,
    Lp.coeFn_compMeasurePreserving f
      (measurePreserving_smul (toRestrictedLorentzGroup A⁻¹) μ)] with k h1 h2
  rw [h1, h2, inducedRepresentation_ofSL2C_apply, Representation.trivial_apply,
    Function.comp_apply]

/-- Suppose the little group acts trivially on the spin space, as for spin zero. Then the state
transformed by a Lorentz transformation depends continuously on its lift `A` in `SL(2, ℂ)`, when
every four-momentum has a neighbourhood of finite measure. -/
lemma continuous_inducedUnitaryRepresentation_trivial_ofSL2C [IsLocallyFiniteMeasure μ]
    (f : Lp E 2 μ) :
    Continuous fun A : SL(2, ℂ) =>
      inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
        (fun _ _ => rfl) μ (ofSL2C A) f := by
  simp only [inducedUnitaryRepresentation_trivial_ofSL2C]
  have hg : Continuous fun A : SL(2, ℂ) =>
      (⟨fun k => toRestrictedLorentzGroup A⁻¹ • k, continuous_const_smul _⟩ :
        C(MulAction.orbit (restricted 3) q, MulAction.orbit (restricted 3) q)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_smul.comp
      ((continuous_toRestrictedLorentzGroup.comp (continuous_inv.comp continuous_fst)).prodMk
        continuous_snd))
  exact continuous_const.compMeasurePreservingLp hg (fun A => measurePreserving_smul _ μ)
    ENNReal.ofNat_ne_top

/-- Suppose the little group acts trivially on the spin space, as for spin zero. Then the state
transformed by `ofTranslation x.1 * ofSL2C x.2` depends continuously on the translation
four-vector `x.1` and the lift `x.2` together. -/
lemma continuous_inducedUnitaryRepresentation_trivial_ofTranslation_mul_ofSL2C
    [IsLocallyFiniteMeasure μ] (f : Lp E 2 μ) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
        (fun _ _ => rfl) μ (ofTranslation x.1 * ofSL2C x.2) f := by
  have h1 := continuous_inducedUnitaryRepresentation_ofTranslation_apply ℏ L hL
    (Representation.trivial ℂ _ E) continuous_snd (fun _ _ => rfl) μ
  have h2 := continuous_inducedUnitaryRepresentation_trivial_ofSL2C ℏ L hL μ f
  refine (h1.comp (continuous_fst.prodMk (h2.comp continuous_snd))).congr fun x => ?_
  simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]

/-!

## E. Strong continuity for any spin

-/

/-- First move the momenta of the state `f` back by a Lorentz transformation, leaving the spin
alone. Then apply the same Lorentz transformation, with lift `A`, in the induced representation.
At almost every momentum `k`, the result is `f k` turned by the Wigner element of the Lorentz
transformation with lift `A`, at the momentum `toRestrictedLorentzGroup A⁻¹ • k`. -/
lemma coeFn_inducedUnitaryRepresentation_ofSL2C_inducedUnitaryRepresentation_trivial_ofSL2C_inv
    (A : SL(2, ℂ)) (f : Lp E 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A)
        (inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
          (fun _ _ => rfl) μ (ofSL2C A⁻¹) f) =ᵐ[μ] fun k =>
      D ⟨wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k),
        L.wignerElement_mem_comap_stabilizer (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k).2⟩
        (f k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A) _,
    inducedRepresentation_ae_eq ℏ L D (ofSL2C A)
      (coeFn_inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
        (fun _ _ => rfl) μ (ofSL2C A⁻¹) f)] with k h1 h2
  have hk : toRestrictedLorentzGroup A⁻¹⁻¹ • toRestrictedLorentzGroup A⁻¹ • k = k := by
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  rw [h1, h2, inducedRepresentation_ofSL2C_apply, inducedRepresentation_ofSL2C_apply,
    Representation.trivial_apply, hk]

/-- First move the momenta of the state `f` back by a Lorentz transformation, leaving the spin
alone. Then apply the same Lorentz transformation, with lift `A`, in the induced representation.
The result tends to `f` as `A` tends to the identity, when the matrices of the standard Lorentz
transformations `L` depend continuously on the four-momentum along the orbit at almost every
four-momentum. -/
lemma tendsto_inducedUnitaryRepresentation_ofSL2C_inducedUnitaryRepresentation_trivial_ofSL2C_inv
    (hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k)
    (f : Lp E 2 μ) :
    Tendsto (fun A : SL(2, ℂ) => inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A)
      (inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
        (fun _ _ => rfl) μ (ofSL2C A⁻¹) f)) (𝓝 1) (𝓝 f) := by
  set F := fun A : SL(2, ℂ) => inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A)
    (inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ E) continuous_snd
      (fun _ _ => rfl) μ (ofSL2C A⁻¹) f)
  set W := fun (A : SL(2, ℂ)) (k : MulAction.orbit (restricted 3) q) =>
    (⟨wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k),
      L.wignerElement_mem_comap_stabilizer (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k).2⟩ :
      (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
  have hae : ∀ A, ⇑(F A - f) =ᵐ[μ] fun k => D (W A k) (f k) - f k := fun A => by
    filter_upwards [Lp.coeFn_sub (F A) f,
      coeFn_inducedUnitaryRepresentation_ofSL2C_inducedUnitaryRepresentation_trivial_ofSL2C_inv
        ℏ L hL D hD hD' μ A f] with k h1 h2
    rw [h1, Pi.sub_apply]
    exact congrArg (· - f k) h2
  have hf : Integrable (fun k => ‖f k‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (1 : SL(2, ℂ)))
    (F := fun A k => ‖D (W A k) (f k) - f k‖ ^ 2) (f := fun _ => 0) (fun k => 4 * ‖f k‖ ^ 2)
    (Eventually.of_forall fun A => ((Lp.aestronglyMeasurable (F A - f)).norm.pow 2).congr
      (by filter_upwards [hae A] with k hk; simp only [Pi.pow_apply, hk]))
    (Eventually.of_forall fun A => ae_of_all _ fun k => ?_) (hf.const_mul 4)
    (hLc.mono fun k hk => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hlim.sqrt
    rw [integral_zero, Real.sqrt_zero] at h
    refine h.congr fun A => ?_
    rw [← Real.sqrt_sq (norm_nonneg _), L2.norm_sq_eq_integral_norm_sq]
    exact congrArg Real.sqrt (integral_congr_ae (by filter_upwards [hae A] with k hk; rw [hk]))
  · have h := norm_sub_le (D (W A k) (f k)) (f k)
    rw [hD'] at h
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (D (W A k) (f k) - f k)]
  · have h := (hD.tendsto (1, f k)).comp
      ((L.tendsto_wignerElement_ofSL2C k hk).prodMk_nhds tendsto_const_nhds)
    rw [D.map_one, one_apply_eq_self] at h
    have h' := (h.sub_const (f k)).norm.pow 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at h'
    exact h'

/-- The state `f` transformed by a Lorentz transformation tends to `f` as its lift `A` in
`SL(2, ℂ)` tends to the identity. This needs two assumptions. At almost every four-momentum, the
matrices of the standard Lorentz transformations `L` depend continuously on the four-momentum along
the orbit. Every four-momentum has a neighbourhood of finite measure. -/
lemma tendsto_inducedUnitaryRepresentation_ofSL2C_one [IsLocallyFiniteMeasure μ]
    (hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k)
    (f : Lp E 2 μ) :
    Tendsto (fun A : SL(2, ℂ) => inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A) f)
      (𝓝 1) (𝓝 f) := by
  set T := fun A : SL(2, ℂ) => inducedUnitaryRepresentation ℏ L hL
    (Representation.trivial ℂ _ E) continuous_snd (fun _ _ => rfl) μ (ofSL2C A⁻¹) f
  have hT : Tendsto T (𝓝 1) (𝓝 f) := by
    have h := ((continuous_inducedUnitaryRepresentation_trivial_ofSL2C ℏ L hL μ f).comp
      continuous_inv).tendsto 1
    simp only [Function.comp_apply, inv_one, map_one, one_apply_eq_self] at h
    exact h
  have h2 :=
    tendsto_inducedUnitaryRepresentation_ofSL2C_inducedUnitaryRepresentation_trivial_ofSL2C_inv
      ℏ L hL D hD hD' μ hLc f
  have h1 : Tendsto (fun A => inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A) f -
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A) (T A)) (𝓝 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub, norm_inducedUnitaryRepresentation]
    simpa using (hT.const_sub f).norm
  have h := h1.add h2
  rw [zero_add] at h
  exact h.congr fun A => sub_add_cancel _ _

/-- The state `f` transformed by a Lorentz transformation depends continuously on its lift `A` in
`SL(2, ℂ)`. This needs two assumptions. At almost every four-momentum, the matrices of the standard
Lorentz transformations `L` depend continuously on the four-momentum along the orbit. Every
four-momentum has a neighbourhood of finite measure. -/
lemma continuous_inducedUnitaryRepresentation_ofSL2C [IsLocallyFiniteMeasure μ]
    (hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k)
    (f : Lp E 2 μ) :
    Continuous fun A : SL(2, ℂ) =>
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A) f := by
  rw [continuous_iff_continuousAt]
  intro A₀
  have hA : Tendsto (fun A : SL(2, ℂ) => A * A₀⁻¹) (𝓝 A₀) (𝓝 1) := by
    simpa using (continuous_mul_const A₀⁻¹).tendsto A₀
  have h := (tendsto_inducedUnitaryRepresentation_ofSL2C_one ℏ L hL D hD hD' μ hLc
    (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofSL2C A₀) f)).comp hA
  refine h.congr fun A => ?_
  rw [Function.comp_apply, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- The state transformed by `ofTranslation x.1 * ofSL2C x.2` depends continuously on the
translation four-vector `x.1` and the lift `x.2` together. This needs two assumptions. At almost
every four-momentum, the matrices of the standard Lorentz transformations `L` depend continuously
on the four-momentum along the orbit. Every four-momentum has a neighbourhood of finite measure. -/
lemma continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C [IsLocallyFiniteMeasure μ]
    (hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k)
    (f : Lp E 2 μ) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation x.1 * ofSL2C x.2) f := by
  have h1 := continuous_inducedUnitaryRepresentation_ofTranslation_apply ℏ L hL D hD hD' μ
  have h2 := continuous_inducedUnitaryRepresentation_ofSL2C ℏ L hL D hD hD' μ hLc f
  refine (h1.comp (continuous_fst.prodMk (h2.comp continuous_snd))).congr fun x => ?_
  simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]

/-- The one-particle representation is strongly continuous on the Poincaré cover. -/
lemma continuous_inducedUnitaryRepresentation [IsLocallyFiniteMeasure μ]
    (hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k)
    (f : Lp E 2 μ) :
    Continuous fun g => inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f := by
  have h := continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C
    ℏ L hL D hD hD' μ hLc f
  refine (h.comp (continuous_translation.prodMk continuous_lorentz)).congr fun g => ?_
  simp only [Function.comp_apply, ofTranslation_mul_ofSL2C]

/-- A one-particle state transformed by an element of the Poincaré cover depends continuously on
the element and the state together. -/
lemma continuous_inducedUnitaryRepresentation_apply [IsLocallyFiniteMeasure μ]
    (hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : MulAction.orbit (restricted 3) q => (L p).1) k) :
    Continuous fun x : ISL2C × Lp E 2 μ => inducedUnitaryRepresentation ℏ L hL D hD hD' μ x.1 x.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun g => (isometry_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g).lipschitzWith)
    (continuous_inducedUnitaryRepresentation ℏ L hL D hD hD' μ hLc)

end Lorentz.ISL2C
