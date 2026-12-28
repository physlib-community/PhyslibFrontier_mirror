/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Resolvent
/-!

# The spectrum condition for the four-momentum operator

## i. Overview

A physical particle has nonnegative energy. In quantum field theory this is the spectrum
condition. The four-momenta of the states lie in the causal future of the origin, the forward
light cone and its interior. Here we show it on the one-particle Hilbert space of a momentum
orbit, in two forms. Expectation values of the four-momentum along four-vectors in the causal
future of the origin are nonnegative. And the spectrum of the four-momentum operator along such a
four-vector has a lower bound, fixed by the orbit and the four-vector.

Take the orbit of a reference momentum `q` in the causal future of the origin. Every four-momentum
`k` of the orbit is then in the causal future of the origin too, with `⟪k, k⟫ₘ = ⟪q, q⟫ₘ`. Take a
four-vector `a` in the causal future of the origin. By the reverse Cauchy–Schwarz inequality,
`⟪k, a⟫ₘ` is at least `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. The four-momentum operator along `a` multiplies the
wave function at `k` by `⟪k, a⟫ₘ`. So its expectation value in a state `f` is at least
`√⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖f‖ ^ 2`. In particular it is nonnegative.

The same bound describes the spectrum. Take a real number `r` below `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. It keeps
a positive distance from every value `⟪k, a⟫ₘ`. So the four-momentum operator along `a` has a
resolvent at `r`, as built in `Resolvent.lean`. The four-momentum operator along `a` minus `r` is
then a bijection from its domain onto the Hilbert space, with a bounded inverse. So `r` is not in
the spectrum.

Now take a four-vector `a` in the causal past of the origin. The operator along `a` is minus the
operator along `-a`. So its expectation value in a state `f` is at most
`-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ) * ‖f‖ ^ 2`, and in particular nonpositive. Every real number above
`-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)` is outside its spectrum.

Along the time basis vector the four-momentum operator measures the energy divided by the speed of
light. Its expectation value is then at least `√⟪q, q⟫ₘ` times the squared norm of the state. On a
massive orbit, `√⟪q, q⟫ₘ` is the product of the mass and the speed of light. So the energy of a
massive particle is at least its rest energy. No energy below the rest energy is in the spectrum.
The file `Spectrum.lean` shows that the spectrum of energy divided by the speed of light
contains every value from `√⟪q, q⟫ₘ` upwards.

## ii. Key results

- `Lorentz.ISL2C.sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator` : the lower bound on
  the expectation value of the four-momentum operator along a four-vector in the causal future of
  the origin.
- `Lorentz.ISL2C.re_inner_fourMomentumOperator_nonneg` : this expectation value is nonnegative.
- `Lorentz.ISL2C.re_inner_fourMomentumOperator_le_neg_sqrt_mul_sqrt_mul_norm_sq` : the upper
  bound on the expectation value along a four-vector in the causal past of the origin.
- `Lorentz.ISL2C.re_inner_fourMomentumOperator_nonpos` : this expectation value is nonpositive.
- `Lorentz.ISL2C.sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator_basis_inl` : the energy is at
  least the rest energy.
- `Lorentz.ISL2C.bijective_fourMomentumOperator_sub_smul_of_lt` : below the lower bound, the
  four-momentum operator minus a real number is a bijection from its domain onto the Hilbert space.
- `Lorentz.ISL2C.norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt` : its inverse is bounded.
- `Lorentz.ISL2C.bijective_fourMomentumOperator_basis_inl_sub_smul_of_lt` : no energy below the
  rest energy is in the spectrum.
- `Lorentz.ISL2C.bijective_fourMomentumOperator_sub_smul_of_neg_sqrt_lt` : along a
  four-vector in the causal past of the origin, above the upper bound, the four-momentum operator
  minus a real number is a bijection from its domain onto the Hilbert space.
- `Lorentz.ISL2C.norm_le_mul_norm_fourMomentumOperator_sub_smul_of_neg_sqrt_lt` : its inverse is
  bounded.

## iii. Table of contents

- A. The bounds on the four-momentum
- B. The energy
- C. The spectrum below the lower bound
- D. The spectrum above the upper bound

## iv. References

* Wikipedia, Wightman axioms, section W0 (assumptions of relativistic quantum mechanics), the
  spectrum of the energy-momentum operator lies in the forward cone.
  <https://en.wikipedia.org/wiki/Wightman_axioms#W0_(assumptions_of_relativistic_quantum_mechanics)>
  [ref: wikipedia_wightman_axioms]
* Wikipedia, Resolvent formalism, introduction, the resolvent `R(z; A) = (A - zI)⁻¹` of an
  operator `A`, which carries its spectral properties.
  <https://en.wikipedia.org/wiki/Resolvent_formalism> [ref: wikipedia_resolvent_formalism]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orthochronous Lorentz transformations keep the sign of the time
  component of vectors that are not spacelike, so they keep each orbit of a given energy sign.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5,
  Proposition 30 (the reverse Cauchy–Schwarz inequality, stated there for timelike vectors).
  <https://doi.org/10.1016/S0079-8169(08)60040-9>. [ref: oneill1983semi]
* Wikipedia contributors, Minkowski space, section Properties of time-like vectors, subsection
  Norm and reversed Cauchy inequality (the inequality for two timelike vectors in the same light
  cone). <https://en.wikipedia.org/wiki/Minkowski_space#Norm_and_reversed_Cauchy_inequality>.
  [ref: wikipedia_minkowski_space]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open LorentzGroup MeasureTheory Filter
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (μ : Measure (MulAction.orbit (restricted 3) q))

/-!

## A. The bounds on the four-momentum

-/

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
The expectation value of the four-momentum operator along `a`, in a state `f` of its domain, is
at least `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ` times the squared norm of `f`. The bound comes from the reverse
Cauchy–Schwarz inequality for causal vectors, which O'Neill, Chapter 5, Proposition 30 states for
timelike vectors. -/
lemma sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator
    (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3} (ha : Vector.causallyFollows 0 a)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    √⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2 ≤
      RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ a f)) := by
  have hpt : (fun k => RCLike.re (inner ℂ ((f : Lp E 2 μ) k) (fourMomentumOperator μ a f k)))
      =ᵐ[μ] fun k : MulAction.orbit (restricted 3) q =>
        ⟪(k : Vector 3), a⟫ₘ * ‖(f : Lp E 2 μ) k‖ ^ 2 := by
    filter_upwards [coeFn_fourMomentumOperator μ a f] with k hk
    rw [hk, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have hf2 := (Lp.memLp (f : Lp E 2 μ)).integrable_norm_pow two_ne_zero
  rw [L2.norm_sq_eq_integral_norm_sq, ← integral_const_mul, L2.inner_def,
    ← integral_re (L2.integrable_inner _ _), integral_congr_ae hpt]
  refine integral_mono_ae (hf2.const_mul _) ((L2.integrable_inner _ _).re.congr hpt)
    (ae_of_all _ fun k => mul_le_mul_of_nonneg_right
      (Vector.sqrt_mul_sqrt_le_minkowskiProduct_of_mem_orbit hq ha k.2) (sq_nonneg _))

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
The expectation value of the four-momentum operator along `a`, in a state `f` of its domain, is
nonnegative. -/
lemma re_inner_fourMomentumOperator_nonneg (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3}
    (ha : Vector.causallyFollows 0 a) (f : (fourMomentumOperator (E := E) μ a).domain) :
    0 ≤ RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ a f)) :=
  (by positivity : (0 : ℝ) ≤ √⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2).trans
    (sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator μ hq ha f)

/-- Take a reference momentum `q` in the causal future of the origin, and a four-vector `a` in the
causal past of the origin. The expectation value of the four-momentum operator along `a`, in a
state `f` of its domain, is at most `-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)` times the squared norm of `f`. -/
lemma re_inner_fourMomentumOperator_le_neg_sqrt_mul_sqrt_mul_norm_sq
    (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3} (ha : Vector.causallyFollows 0 (-a))
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ a f)) ≤
      -(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2) := by
  have h := sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator μ hq ha
    ⟨(f : Lp E 2 μ), (mem_domain_fourMomentumOperator_neg_iff (E := E) μ (a := a)).2 f.2⟩
  rw [fourMomentumOperator_neg μ (f : Lp E 2 μ) f.2, inner_neg_right,
    Vector.minkowskiProduct_neg_neg, map_neg] at h
  linarith

/-- Take a reference momentum `q` in the causal future of the origin, and a four-vector `a` in the
causal past of the origin. The expectation value of the four-momentum operator along `a`, in a
state `f` of its domain, is nonpositive. -/
lemma re_inner_fourMomentumOperator_nonpos (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3}
    (ha : Vector.causallyFollows 0 (-a)) (f : (fourMomentumOperator (E := E) μ a).domain) :
    RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ a f)) ≤ 0 :=
  (re_inner_fourMomentumOperator_le_neg_sqrt_mul_sqrt_mul_norm_sq μ hq ha f).trans
    (neg_nonpos.2 (by positivity))

/-!

## B. The energy

-/

/-- Take a reference momentum `q` in the causal future of the origin. The four-momentum operator
along the time basis vector measures the energy divided by the speed of light. Its expectation
value in a state `f` of its domain is at least `√⟪q, q⟫ₘ` times the squared norm of `f`. On a
massive orbit, `√⟪q, q⟫ₘ` is the product of the mass and the speed of light. -/
lemma sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator_basis_inl
    (hq : Vector.causallyFollows 0 q)
    (f : (fourMomentumOperator (E := E) μ (Vector.basis (Sum.inl 0))).domain) :
    √⟪q, q⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2 ≤
      RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ (Vector.basis (Sum.inl 0)) f)) := by
  have h := sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator μ hq
    Vector.causallyFollows_zero_basis_inl f
  rwa [Vector.minkowskiProduct_basis_inl_self, Real.sqrt_one, mul_one] at h

/-!

## C. The spectrum below the lower bound

-/

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
A real number `r` keeps a distance of at least `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ - r` from the component
`⟪k, a⟫ₘ` of every four-momentum `k` on the orbit of `q`. -/
private lemma sqrt_mul_sqrt_sub_le_norm_minkowskiProduct_sub (hq : Vector.causallyFollows 0 q)
    {a : SpaceTime 3} (ha : Vector.causallyFollows 0 a) {r : ℝ}
    (k : MulAction.orbit (restricted 3) q) :
    √⟪q, q⟫ₘ * √⟪a, a⟫ₘ - r ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - r‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (sub_le_sub_right (Vector.sqrt_mul_sqrt_le_minkowskiProduct_of_mem_orbit hq ha k.2) r).trans
    (le_abs_self _)

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
Take a real number `r` below `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. Then the four-momentum operator along `a` minus
`r` is a bijection from its domain onto the one-particle Hilbert space. -/
lemma bijective_fourMomentumOperator_sub_smul_of_lt (hq : Vector.causallyFollows 0 q)
    {a : SpaceTime 3} (ha : Vector.causallyFollows 0 a) {r : ℝ}
    (hr : r < √⟪q, q⟫ₘ * √⟪a, a⟫ₘ) :
    Function.Bijective fun f : (fourMomentumOperator (E := E) μ a).domain =>
      fourMomentumOperator μ a f - (r : ℂ) • (f : Lp E 2 μ) :=
  bijective_fourMomentumOperator_sub_smul
    ⟨_, sub_pos.2 hr, sqrt_mul_sqrt_sub_le_norm_minkowskiProduct_sub hq ha⟩

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
Take a real number `r` below `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. Then the inverse of the four-momentum operator
along `a` minus `r` is bounded. Take a state `f` of the domain of the four-momentum operator along
`a`. Apply the operator to `f` and subtract `r` times `f`. The norm of `f` is at most
`(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ - r)⁻¹` times the norm of the result. -/
lemma norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt (hq : Vector.causallyFollows 0 q)
    {a : SpaceTime 3} (ha : Vector.causallyFollows 0 a) {r : ℝ}
    (hr : r < √⟪q, q⟫ₘ * √⟪a, a⟫ₘ) (f : (fourMomentumOperator (E := E) μ a).domain) :
    ‖(f : Lp E 2 μ)‖ ≤
      (√⟪q, q⟫ₘ * √⟪a, a⟫ₘ - r)⁻¹ * ‖fourMomentumOperator μ a f - (r : ℂ) • (f : Lp E 2 μ)‖ :=
  norm_le_mul_norm_fourMomentumOperator_sub_smul (sub_pos.2 hr)
    (sqrt_mul_sqrt_sub_le_norm_minkowskiProduct_sub hq ha) f

/-- Take a reference momentum `q` in the causal future of the origin. Take a real number `r` below
`√⟪q, q⟫ₘ`. On a massive orbit, this is an energy below the rest energy, divided by the speed of
light. Then the four-momentum operator along the time basis vector minus `r` is a bijection from
its domain onto the one-particle Hilbert space. -/
lemma bijective_fourMomentumOperator_basis_inl_sub_smul_of_lt (hq : Vector.causallyFollows 0 q)
    {r : ℝ} (hr : r < √⟪q, q⟫ₘ) :
    Function.Bijective
      fun f : (fourMomentumOperator (E := E) μ (Vector.basis (Sum.inl 0))).domain =>
        fourMomentumOperator μ (Vector.basis (Sum.inl 0)) f - (r : ℂ) • (f : Lp E 2 μ) := by
  refine bijective_fourMomentumOperator_sub_smul_of_lt μ hq Vector.causallyFollows_zero_basis_inl ?_
  rwa [Vector.minkowskiProduct_basis_inl_self, Real.sqrt_one, mul_one]

/-!

## D. The spectrum above the upper bound

-/

/-- Take a reference momentum `q` in the causal future of the origin, and a four-vector `a` in the
causal past of the origin. A real number `r` keeps a distance of at least
`r + √⟪q, q⟫ₘ * √⟪a, a⟫ₘ` from the component `⟪k, a⟫ₘ` of every four-momentum `k` on the orbit
of `q`. -/
private lemma add_sqrt_mul_sqrt_le_norm_minkowskiProduct_sub (hq : Vector.causallyFollows 0 q)
    {a : SpaceTime 3} (ha : Vector.causallyFollows 0 (-a)) {r : ℝ}
    (k : MulAction.orbit (restricted 3) q) :
    r + √⟪q, q⟫ₘ * √⟪a, a⟫ₘ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - r‖ := by
  have h := Vector.sqrt_mul_sqrt_le_minkowskiProduct_of_mem_orbit hq ha k.2
  rw [Vector.minkowskiProduct_neg_neg, map_neg] at h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (by linarith : r + √⟪q, q⟫ₘ * √⟪a, a⟫ₘ ≤ -(⟪(k : Vector 3), a⟫ₘ - r)).trans
    (neg_le_abs _)

/-- Take a reference momentum `q` in the causal future of the origin, and a four-vector `a` in the
causal past of the origin. Take a real number `r` above `-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)`. Then the
four-momentum operator along `a` minus `r` is a bijection from its domain onto the one-particle
Hilbert space. -/
lemma bijective_fourMomentumOperator_sub_smul_of_neg_sqrt_lt (hq : Vector.causallyFollows 0 q)
    {a : SpaceTime 3} (ha : Vector.causallyFollows 0 (-a)) {r : ℝ}
    (hr : -(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ) < r) :
    Function.Bijective fun f : (fourMomentumOperator (E := E) μ a).domain =>
      fourMomentumOperator μ a f - (r : ℂ) • (f : Lp E 2 μ) :=
  bijective_fourMomentumOperator_sub_smul
    ⟨_, (by linarith), add_sqrt_mul_sqrt_le_norm_minkowskiProduct_sub hq ha⟩

/-- Take a reference momentum `q` in the causal future of the origin, and a four-vector `a` in the
causal past of the origin. Take a real number `r` above `-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)`. Then the
inverse of the four-momentum operator along `a` minus `r` is bounded. For every state `f` of the
domain, the norm of `f` is at most `(r + √⟪q, q⟫ₘ * √⟪a, a⟫ₘ)⁻¹` times the norm of the operator
minus `r` applied to `f`. -/
lemma norm_le_mul_norm_fourMomentumOperator_sub_smul_of_neg_sqrt_lt
    (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3} (ha : Vector.causallyFollows 0 (-a))
    {r : ℝ} (hr : -(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ) < r) (f : (fourMomentumOperator (E := E) μ a).domain) :
    ‖(f : Lp E 2 μ)‖ ≤
      (r + √⟪q, q⟫ₘ * √⟪a, a⟫ₘ)⁻¹ * ‖fourMomentumOperator μ a f - (r : ℂ) • (f : Lp E 2 μ)‖ :=
  norm_le_mul_norm_fourMomentumOperator_sub_smul ((by linarith))
    (add_sqrt_mul_sqrt_le_norm_minkowskiProduct_sub hq ha) f

end Lorentz.ISL2C
