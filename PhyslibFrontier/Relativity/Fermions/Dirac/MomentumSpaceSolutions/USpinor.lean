/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.DiracOperator
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.SpinOneHalfEquiv
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.StandardBoost
/-!

# The Dirac spinors `u(p)` of a moving massive particle

## i. Overview

A massive particle of spin one-half at rest has the Dirac spinors `(ξ, ξ)`, for a two-component spin
state `ξ` in `ℂ²` (`Fermion.Dirac.spinOneHalfEquiv`). Boosting such a spinor from rest to a
four-momentum `p` on the positive-energy mass shell gives the solution `u(p)` of the Dirac
equation. Up to normalization, it is the `u(p)` of Peskin and Schroeder, section 3.3. Here the
boost is the standard boost `Lorentz.ISL2C.standardBoost`, and the Lorentz action on Dirac spinors
is `Fermion.Dirac.rep`. We call the result `Fermion.Dirac.uSpinor c hm p ξ`, with `c` the speed of
light and `hm` the proof that the mass `m` is positive. It is linear in `ξ`.

Write `P` for the matrix `p⁰ - p⃗·σ⃗` of `p` and `P̄` for `p⁰ + p⃗·σ⃗`. The standard boost `B` is
a Hermitian square root of `P / (m c)`. A Dirac spinor has a left-handed component, on which
`B` acts as `B`, and a dual right-handed component, on which it acts as `(B⁻¹)ᴴ = B⁻¹`. The
inverse `B⁻¹` is a Hermitian square root of `P̄ / (m c)`. So

  `u(p) = (B ξ, B⁻¹ ξ)`.

Peskin and Schroeder write `u(p) = (√(p·σ) ξ, √(p·σ̄) ξ)`, with the positive square roots. Up to
the factor `√(m c)`, these are `B` and `B⁻¹`. Their positivity is not proved here. Our
normalization gives `u = (ξ, ξ)` at rest.

The spinor `u(p)` solves the Dirac equation `p̸ u = m c u` at `p`. Conversely, every solution
at `p` is `u(p)` for exactly one spin state `ξ`. A rotation of the frame turns
`u(p)` into the spinor at the rotated momentum, with the rotated spin state: the spin of a moving
massive particle turns as at rest. Write `‖ξ‖²` for the squared norm `ξ†ξ` of the spin state.
The left-handed and dual right-handed components have the overlap `‖ξ‖²` at every momentum, so
the Lorentz scalar `ū u` is `2 ‖ξ‖²`. The density `u†u` is `2 p⁰ / (m c)` times `‖ξ‖²`, the time
component of a four-vector.

Parity reverses the momentum `p⃗` and exchanges the left-handed and dual right-handed components
of a Dirac spinor. On Dirac spinors it acts by the gamma matrix `γ⁰`, which is
`Fermion.Dirac.gamma (Sum.inl 0)`. Write `p̃` for the parity-reflected four-momentum
`LorentzGroup.parity • p`. The standard boost at `p̃` is `B⁻¹`. So `γ⁰ u(p) = (B⁻¹ ξ, B ξ)` is the
spinor `u(p̃)` with the same spin state. A massive particle of spin one-half seen in a mirror is the
same particle with reversed momentum and unchanged spin state.

Time reversal reverses the momentum and flips the spin. On Dirac spinors it is the antilinear map
`Fermion.Dirac.timeReversal`. It applies charge conjugation `Fermion.Dirac.chargeConjugation`, then
the chirality `γ⁵`, which is `Fermion.Dirac.gamma5`, and then `γ⁰`. It maps `u(p)` with spin state
`ξ` to `u(p̃)` with the flipped spin state `ε ξ*`. Here `ξ*` is the complex conjugate `star ξ`
and `ε` the spinor metric `Fermion.metricRaw`.

For a spin state `ξ`, the density bounds every chiral component of `u(p)` by
`√(2 p⁰ / (m c)) ‖ξ‖`. So the spinors grow at most linearly with the momentum.

Now let `ξ` be a wave function of spin states on the orbit of the rest momentum.
`Lorentz.ISL2C.inducedRepresentationCongr` carries `ξ` to a wave function of Dirac spinors at rest.
The standard boost at the four-momentum `k` carries its value at `k` to the spinor `u(k)` with spin
state `ξ k`. Let `‖k‖` be the Euclidean norm of the four-momentum `k`. If `‖k‖ ^ n` times the norm
of `ξ k` is integrable for every natural number `n`, the same holds for the spinors `u(k)` with
spin states `ξ k`. The Dirac field of a one-particle state needs this to have derivatives.

The plane wave of a four-momentum `p` on the positive-energy shell, times `u(p)`, solves the Dirac
equation `Fermion.Dirac.diracOperator`. For positive reduced Planck constant `ℏ`, this
particle mode has positive frequency.

## ii. Key results

- `Fermion.Dirac.uSpinor` : the Dirac spinor of a moving massive particle with a given spin state.
- `Fermion.Dirac.uSpinor_mem_momentumSpaceSolutions` : it solves the Dirac equation.
- `Fermion.Dirac.existsUnique_uSpinor_eq` : every solution is the spinor of exactly one spin
  state.
- `Fermion.Dirac.uSpinor_apply_eq_mk` : its form `(B ξ, B⁻¹ ξ)`, with `B` the standard boost.
- `Fermion.Dirac.uSpinor_apply_of_mem_massShell` : on the shell, its explicit form
  `(X ξ / s, X̄ ξ / s)`. Here `X` and `X̄` are the matrices `(p + q)⁰ ∓ (p⃗ + q⃗)·σ⃗` of `p` plus
  the rest momentum `q`, and `s = √⟪p + q, p + q⟫ₘ`. The two matrices `X / s` and `X̄ / s` are
  Hermitian square roots of `P / (m c)` and `P̄ / (m c)`.
- `Fermion.Dirac.rep_uSpinor_apply` : rotations turn it into the spinor at the rotated momentum
  with the rotated spin state.
- `Fermion.Dirac.star_left_dotProduct_dualRight_uSpinor` : its two components overlap in `‖ξ‖²`,
  so `ū u = 2 ‖ξ‖²`.
- `Fermion.Dirac.star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor` :
  `u†u = 2 p⁰ / (m c) ‖ξ‖²`.
- `Fermion.Dirac.gamma_inl_zero_uSpinor_apply` : parity, `γ⁰`, turns `u(p)` into `u(p̃)` at the
  parity-reflected four-momentum, with the same spin state.
- `Fermion.Dirac.timeReversal_uSpinor_apply` : time reversal turns `u(p)` with spin state `ξ` into
  `u(p̃)` with the flipped spin state `metricRaw *ᵥ star ξ`.
- `Fermion.Dirac.norm_chiralBasis_equivFun_uSpinor_le` : each chiral component of `u(p)` with
  spin state `ξ` is at most `√(2 p⁰ / (m c)) ‖ξ‖`.
- `Fermion.Dirac.integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor` : let `ξ` be a wave
  function of spin states and `‖k‖` the Euclidean norm of the four-momentum `k`. If `‖k‖ ^ (n + 1)`
  times the norm of `ξ k` is integrable, so is `‖k‖ ^ n` times that of the chiral components of
  `u(k)` with spin state `ξ k`.
- `Fermion.Dirac.diracOperator_planeWave_smul_uSpinor` : the plane wave times `u(p)` solves the
  Dirac equation.

## iii. Table of contents

- A. The Dirac spinors of a moving particle
- B. The explicit form
- C. Rotations
- D. Normalization
- E. Parity and time reversal
- F. Growth with the momentum
- G. Plane waves

## iv. References

* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  sections 2–3, eq. (9), p. 615 (the relativistic wave equation of the electron and its
  four-component spinor solutions).
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6>. [ref: dirac_1928]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, the solutions
  `u(p) = (√(p·σ) ξ, √(p·σ̄) ξ)` of the Dirac equation and their normalization
  `ū u = 2 m ξ†ξ`, `u†u = 2 E ξ†ξ`. [ref: peskin_schroeder_qft]
* Steane, An introduction to spinors, section VI.A, equation (92), the boost of a Dirac spinor
  from rest to the momentum `p`. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.E92>.
  Equation (80), the Lorentz scalar built from the two Weyl components.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.E80>. Equation (82), the time component
  `φ_R†φ_R + χ_L†χ_L` of a four-vector.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.E82>. [ref: steane2013_spinors]
* Steane, An introduction to spinors, section I, the spinor summary, for the two parts of a Dirac
  spinor swapping over under parity. <https://ar5iv.labs.arxiv.org/html/1312.3824#S1>.
  [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for parity on Dirac
  fields and the relation `u(p̃) = γ⁰ u(p)`. [ref: peskin_schroeder_qft]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for time reversal of
  Dirac spinors, which reverses the momentum and flips the spin state. [ref: peskin_schroeder_qft]
* Wikipedia contributors, T-symmetry, section Formal notation, for time reversal of spinors as an
  antilinear map. <https://en.wikipedia.org/wiki/T-symmetry#Formal_notation>.
  [ref: wikipedia_t_symmetry]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector Lorentz.ISL2C Matrix PauliMatrix

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The Dirac spinors of a moving particle

-/

/-- The Dirac spinor `u(p)` of a particle of positive mass `m` with four-momentum `p` and spin
state `ξ` in `ℂ²`. Here `c` is the speed of light. It is the Dirac spinor `(ξ, ξ)` at rest,
boosted to `p` by the standard boost. It depends linearly on the spin state. -/
noncomputable def uSpinor (c : SpeedOfLight) (hm : 0 < m) (p : Lorentz.Vector) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] Dirac :=
  rep (standardBoost c hm p) ∘ₗ (momentumSpaceSolutions c m (restMomentum c m)).subtype ∘ₗ
    (spinOneHalfEquiv c hm.ne').toLinearEquiv.symm.toLinearMap

variable (hm : 0 < m) {p : Lorentz.Vector}

/-- The Dirac spinor `u(p)` with spin state `ξ` is the standard boost at `p` applied to the Dirac
spinor `(ξ, ξ)` at rest. -/
lemma uSpinor_apply (p : Lorentz.Vector) (ξ : EuclideanSpace ℂ (Fin 2)) :
    uSpinor c hm p ξ = rep (standardBoost c hm p) ⟨⟨ξ.ofLp⟩, ⟨ξ.ofLp⟩⟩ := rfl

/-- Let `ξ` be a wave function of spin states in `ℂ²` on the orbit of the rest momentum. Turn it
into a wave function of Dirac spinors at rest, and boost the spinor at each four-momentum `k` by
the standard boost. The result is the Dirac spinor `u(k)` with spin state `ξ k`. Here `ℏ` is the
reduced Planck constant. -/
lemma rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply (ℏ : ℝ)
    (ξ : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m : Lorentz.Vector) →
      EuclideanSpace ℂ (Fin 2))
    (k : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m : Lorentz.Vector)) :
    rep (standardBoost c hm k) (inducedRepresentationCongr ℏ (standardBoost c hm)
      (spinOneHalfEquiv c hm.ne').symm ξ k : Dirac) = uSpinor c hm k.1 (ξ k) := rfl

/-- At rest, the Dirac spinor with spin state `ξ` is `(ξ, ξ)`. -/
@[simp]
lemma uSpinor_restMomentum (ξ : EuclideanSpace ℂ (Fin 2)) :
    uSpinor c hm (restMomentum c m) ξ = ⟨⟨ξ.ofLp⟩, ⟨ξ.ofLp⟩⟩ := by
  rw [uSpinor_apply, standardBoost_restMomentum, map_one, one_apply_eq_self]

/-- For a four-momentum `p` on the positive-energy mass shell, the Dirac spinor `u(p)` solves the
Dirac equation `p̸ u = m c u`, with `m` the mass and `c` the speed of light. -/
lemma uSpinor_mem_momentumSpaceSolutions (hp : p ∈ massShell c m)
    (ξ : EuclideanSpace ℂ (Fin 2)) : uSpinor c hm p ξ ∈ momentumSpaceSolutions c m p := by
  rw [massShell_eq_orbit_restMomentum hm] at hp
  exact rep_apply_mem_momentumSpaceSolutions_of_smul_eq ((standardBoost c hm).smul_eq p hp)
    ((spinOneHalfEquiv c hm.ne').symm ξ).2

/-- For a four-momentum `p` on the positive-energy mass shell, every solution `u` of the Dirac
equation at `p` is the Dirac spinor `u(p)` of exactly one spin state. Its spin state is that of
the solution at rest obtained by boosting `u` back to rest. So the spin states in `ℂ²` label the
solutions at every momentum, not only at rest. -/
lemma existsUnique_uSpinor_eq (hp : p ∈ massShell c m) {u : Dirac}
    (hu : u ∈ momentumSpaceSolutions c m p) :
    ∃! ξ : EuclideanSpace ℂ (Fin 2), uSpinor c hm p ξ = u := by
  rw [massShell_eq_orbit_restMomentum hm] at hp
  have hq : Lorentz.SL2C.toRestrictedLorentzGroup (standardBoost c hm p)⁻¹ • p =
      restMomentum c m := by
    rw [map_inv, inv_smul_eq_iff, (standardBoost c hm).smul_eq p hp]
  refine ⟨spinOneHalfEquiv c hm.ne' ⟨rep (standardBoost c hm p)⁻¹ u,
    rep_apply_mem_momentumSpaceSolutions_of_smul_eq hq hu⟩, ?_, fun ξ hξ => ?_⟩
  · beta_reduce
    rw [uSpinor_apply, ← coe_spinOneHalfEquiv_symm_apply hm.ne',
      Representation.Equiv.symm_apply_apply, Representation.self_inv_apply]
  · subst hξ
    have h : (⟨rep (standardBoost c hm p)⁻¹ (uSpinor c hm p ξ),
        rep_apply_mem_momentumSpaceSolutions_of_smul_eq hq hu⟩ :
          momentumSpaceSolutions c m (restMomentum c m)) = (spinOneHalfEquiv c hm.ne').symm ξ :=
      Subtype.ext (by
        dsimp only
        rw [uSpinor_apply, ← coe_spinOneHalfEquiv_symm_apply hm.ne', Representation.inv_self_apply])
    rw [h, Representation.Equiv.apply_symm_apply]

/-!

## B. The explicit form

-/

/-- The Dirac spinor `u(p)` with spin state `ξ` has left-handed component `B ξ` and dual
right-handed component `B⁻¹ ξ`. Here `B` is the matrix of the standard boost at the four-momentum
`p`. The second component is `(B⁻¹)ᴴ ξ`, and `B` is Hermitian. -/
lemma uSpinor_apply_eq_mk (p : Lorentz.Vector) (ξ : EuclideanSpace ℂ (Fin 2)) :
    uSpinor c hm p ξ = ⟨⟨(standardBoost c hm p).1 *ᵥ ξ.ofLp⟩,
      ⟨((standardBoost c hm p)⁻¹).1 *ᵥ ξ.ofLp⟩⟩ := by
  rw [uSpinor_apply, rep_apply_mk, LeftHandedWeyl.rep_apply, DualRightHandedWeyl.rep_apply,
    Lorentz.SL2C.inverse_coe, conjTranspose_coe_standardBoost_inv]

/-- Let `q` be the rest momentum and `p` a four-momentum on the positive-energy mass shell. Write
`s` for `√⟪p + q, p + q⟫ₘ`. The Dirac spinor `u(p)` with spin state `ξ` is `(X ξ / s, X̄ ξ / s)`.
Here `X = Lorentz.Vector.toHermitianMatrix (p + q)` and `X̄ = ∑ μ, (p + q) μ • σ μ` are the
matrices `(p + q)⁰ ∓ (p⃗ + q⃗)·σ⃗` of `p + q`. The first matrix `X / s` is a Hermitian square
root of `P / (m c)`, and the second `X̄ / s` one of `P̄ / (m c)`. Here `P` is `p⁰ - p⃗·σ⃗`, `P̄` is
`p⁰ + p⃗·σ⃗`, `m` is the mass and `c` the speed of light. Peskin and Schroeder's
`u(p) = (√(p·σ) ξ, √(p·σ̄) ξ)` uses the positive square roots, which these matrices are up to
`√(m c)`. Their positivity is not proved here. -/
lemma uSpinor_apply_of_mem_massShell (hp : p ∈ massShell c m) (ξ : EuclideanSpace ℂ (Fin 2)) :
    uSpinor c hm p ξ =
      ⟨⟨((((√⟪p + restMomentum c m, p + restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹) •
          Lorentz.Vector.toHermitianMatrix (p + restMomentum c m)) *ᵥ ξ.ofLp⟩,
        ⟨((((√⟪p + restMomentum c m, p + restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹) •
          ∑ μ, (p + restMomentum c m : Lorentz.Vector) μ • σ μ) *ᵥ ξ.ofLp⟩⟩ := by
  rw [uSpinor_apply_eq_mk, coe_standardBoost hm hp, coe_standardBoost_inv hm hp]

/-!

## C. Rotations

-/

/-- Let `R` be a rotation, an element of the lifted little group `SU(2)` of the rest momentum.
Let `p` be a four-momentum on the positive-energy mass shell. Then `rep R` turns the Dirac spinor
`u(p)` with spin state `ξ` into the Dirac spinor at the rotated momentum `toLorentzGroup R • p`.
Its spin state is `ξ` turned by `R`. So the spin of a moving massive particle turns under
rotations exactly as at rest. -/
lemma rep_uSpinor_apply {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) (restMomentum c m)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (hp : p ∈ massShell c m) (ξ : EuclideanSpace ℂ (Fin 2)) :
    rep R (uSpinor c hm p ξ) = uSpinor c hm (Lorentz.SL2C.toLorentzGroup R • p)
      (spinOneHalfRepresentation c m ⟨R, hR⟩ ξ) := by
  have hξ : rep R ((spinOneHalfEquiv c hm.ne').symm ξ : Dirac) =
      ((spinOneHalfEquiv c hm.ne').symm (spinOneHalfRepresentation c m ⟨R, hR⟩ ξ) : Dirac) := by
    rw [← coe_littleGroupRep_apply ⟨R, hR⟩]
    conv_rhs => rw [← (spinOneHalfEquiv c hm.ne').apply_symm_apply ξ,
      ← spinOneHalfEquiv_littleGroupRep_apply hm.ne', Representation.Equiv.symm_apply_apply]
  rw [uSpinor_apply, uSpinor_apply, ← coe_spinOneHalfEquiv_symm_apply hm.ne',
    ← coe_spinOneHalfEquiv_symm_apply hm.ne', ← hξ, ← mul_standardBoost_mul_inv hm hR hp,
    map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]

/-!

## D. Normalization

-/

/-- The left-handed component `ψ` and the dual right-handed component `χ` of the Dirac spinor
`u(p)` with spin state `ξ` overlap in `ψ†χ = ‖ξ‖²`, at every four-momentum `p`. Here `‖ξ‖²` is
the squared norm of the spin state. The overlap is the same as at rest because the standard boost
is Hermitian. So the Lorentz scalar `ū u = ψ†χ + χ†ψ` is `2 ‖ξ‖²`. -/
lemma star_left_dotProduct_dualRight_uSpinor (p : Lorentz.Vector)
    (ξ : EuclideanSpace ℂ (Fin 2)) :
    star (uSpinor c hm p ξ).left.val ⬝ᵥ (uSpinor c hm p ξ).dualRight.val =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [uSpinor_apply_eq_mk]
  simp only
  rw [star_coe_standardBoost_mulVec_dotProduct_coe_standardBoost_inv_mulVec, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

/-- Let `p` be a four-momentum on the positive-energy mass shell. The Dirac spinor `u(p)` with
spin state `ξ` has the density `u†u = 2 p⁰ / (m c) ‖ξ‖²`. Here `‖ξ‖²` is the squared norm of the
spin state, `m` the mass and `c` the speed of light. The density is the time component of a
four-vector, so it grows with the energy. The proof adds the squares `P / (m c)` and
`P̄ / (m c)` of the two boost matrices, which give `2 p⁰ / (m c)` times the identity. Here `P` is
`p⁰ - p⃗·σ⃗` and `P̄` is `p⁰ + p⃗·σ⃗`. -/
lemma star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor
    (hp : p ∈ massShell c m) (ξ : EuclideanSpace ℂ (Fin 2)) :
    star (uSpinor c hm p ξ).left.val ⬝ᵥ (uSpinor c hm p ξ).left.val +
        star (uSpinor c hm p ξ).dualRight.val ⬝ᵥ (uSpinor c hm p ξ).dualRight.val =
      ((2 * p.timeComponent / (m * c.val) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hsum : (standardBoost c hm p).1 * (standardBoost c hm p).1 +
      ((standardBoost c hm p)⁻¹).1 * ((standardBoost c hm p)⁻¹).1 =
      (2 * p.timeComponent / (m * c.val)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [coe_standardBoost_mul_self hm hp, coe_standardBoost_inv_mul_self hm hp, ← _root_.smul_add,
      Lorentz.Vector.toHermitianMatrix_eq_smul_one_sub_vectorMatrix,
      sum_pauliMatrix_eq_smul_one_add_vectorMatrix, ← timeComponent_eq_apply_inl_zero]
    module
  rw [uSpinor_apply_eq_mk, star_mulVec, star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, conjTranspose_standardBoost,
    conjTranspose_coe_standardBoost_inv, ← dotProduct_add, ← add_mulVec, hsum, smul_mulVec,
    one_mulVec, dotProduct_smul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-!

## E. Parity and time reversal

-/

/-- Parity maps the Dirac spinor `u(p)` with spin state `ξ` to the Dirac spinor at the
parity-reflected four-momentum with the same spin state. On Dirac spinors, parity acts by the
gamma matrix `γ⁰`, which is `gamma (Sum.inl 0)`. -/
lemma gamma_inl_zero_uSpinor_apply (p : Lorentz.Vector) (ξ : EuclideanSpace ℂ (Fin 2)) :
    gamma (Sum.inl 0) (uSpinor c hm p ξ) =
      uSpinor c hm ((LorentzGroup.parity : LorentzGroup 3) • p) ξ := by
  rw [uSpinor_apply_eq_mk, uSpinor_apply_eq_mk, gamma_inl_zero_apply, standardBoost_parity_smul,
    inv_inv]

/-- Time reversal maps the Dirac spinor `u(p)` with spin state `ξ` to the Dirac spinor at the
parity-reflected four-momentum with the flipped spin state. -/
lemma timeReversal_uSpinor_apply (p : Lorentz.Vector) (ξ : EuclideanSpace ℂ (Fin 2)) :
    timeReversal (uSpinor c hm p ξ) =
      uSpinor c hm ((LorentzGroup.parity : LorentzGroup 3) • p)
        (WithLp.toLp 2 (metricRaw *ᵥ star ξ.ofLp)) := by
  rw [timeReversal_apply, ← gamma_inl_zero_uSpinor_apply, uSpinor_apply,
    chargeConjugation_rep_apply, chargeConjugation_mk, ← mul_apply_eq_comp gamma5,
    ← rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp, gamma5_apply_mk, LeftHandedWeyl.neg_mk,
    neg_neg, uSpinor_apply]

/-!

## F. Growth with the momentum

-/

open MeasureTheory
open scoped ComplexOrder

/-- Let `p` be a four-momentum on the positive-energy mass shell. Each chiral component of the
Dirac spinor `u(p)` with spin state `ξ` has modulus at most `√(2 p⁰ / (m c)) ‖ξ‖`, with `m` the
mass and `c` the speed of light. -/
lemma norm_chiralBasis_equivFun_uSpinor_le (hp : p ∈ massShell c m)
    (ξ : EuclideanSpace ℂ (Fin 2)) :
    ‖chiralBasis.equivFun (uSpinor c hm p ξ)‖ ≤
      √(2 * p.timeComponent / (m * c.val)) * ‖ξ‖ := by
  have hd := congrArg Complex.re
    (star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor hm hp ξ)
  rw [Complex.add_re, Complex.ofReal_re] at hd
  have hl := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (uSpinor c hm p ξ).left.val)).1
  have hr :=
    (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (uSpinor c hm p ξ).dualRight.val)).1
  exact norm_chiralBasis_equivFun_le_of_re_star_dotProduct_le _ (norm_nonneg ξ) (by linarith)
    (by linarith)

/-- Let `p` be a four-momentum on the positive-energy mass shell. Each chiral component of the
Dirac spinor `u(p)` with spin state `ξ` has modulus at most `2 / (m c) ‖p‖ ‖ξ‖`. Here `‖p‖` is the
Euclidean norm of `p`. `m` is the mass and `c` the speed of light. -/
lemma norm_chiralBasis_equivFun_uSpinor_le_mul_norm (hp : p ∈ massShell c m)
    (ξ : EuclideanSpace ℂ (Fin 2)) :
    ‖chiralBasis.equivFun (uSpinor c hm p ξ)‖ ≤ 2 / (m * c.val) * ‖p‖ * ‖ξ‖ := by
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  have h1 : m * c.val ≤ p.timeComponent := by
    rw [timeComponent_eq_sqrt_of_mem_massShell hp]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := timeComponent_le_norm p
  have h3 : 1 ≤ 2 * p.timeComponent / (m * c.val) := by
    rw [le_div_iff₀ hmc]
    linarith
  refine (norm_chiralBasis_equivFun_uSpinor_le hm hp ξ).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ξ))
  refine (Real.sqrt_le_self_iff.2 (Or.inr h3)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hmc.le

/-- A wave function `ξ` of spin states on the orbit of the rest momentum gives Dirac spinors
`u(k)` whose chiral components depend measurably on the four-momentum `k`, when `ξ` does. Here
measurable means almost everywhere strongly measurable for the measure `ν` on the orbit. -/
lemma aestronglyMeasurable_chiralBasis_equivFun_uSpinor
    {ν : Measure (MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m))}
    {ξ : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m) →
      EuclideanSpace ℂ (Fin 2)} (hξ : AEStronglyMeasurable ξ ν) :
    AEStronglyMeasurable (fun k : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m) =>
      chiralBasis.equivFun (uSpinor c hm k.1 (ξ k))) ν := by
  have hB : AEStronglyMeasurable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m) => (standardBoost c hm k).1) ν :=
    ((measurable_coe_standardBoost hm).comp measurable_subtypeVal).aestronglyMeasurable
  have hg : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) =>
      ![(x.1 *ᵥ x.2.ofLp) 0, (x.1 *ᵥ x.2.ofLp) 1, (x.1.adjugate *ᵥ x.2.ofLp) 0,
        (x.1.adjugate *ᵥ x.2.ofLp) 1] := by
    have h1 : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) =>
        x.1 *ᵥ x.2.ofLp :=
      continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have h2 : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) =>
        x.1.adjugate *ᵥ x.2.ofLp :=
      continuous_fst.matrix_adjugate.matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [((continuous_apply 0).comp h1).congr fun _ => rfl,
      ((continuous_apply 1).comp h1).congr fun _ => rfl,
      ((continuous_apply 0).comp h2).congr fun _ => rfl,
      ((continuous_apply 1).comp h2).congr fun _ => rfl]
  refine (hg.comp_aestronglyMeasurable (hB.prodMk hξ)).congr (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [uSpinor_apply_eq_mk, chiralBasis_equivFun_apply, Matrix.SpecialLinearGroup.coe_inv]

/-- Let `ξ` be a wave function of spin states on the orbit of the rest momentum, and `n` a
natural number. If `‖k‖ ^ (n + 1)` times the norm of `ξ k` is integrable, then so is `‖k‖ ^ n`
times the norm of the chiral components of the Dirac spinor `u(k)` with spin state `ξ k`. Here `k`
is the four-momentum on the orbit and `‖k‖` its Euclidean norm. -/
lemma integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor
    {ν : Measure (MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m))}
    {ξ : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m) →
      EuclideanSpace ℂ (Fin 2)} (hξ : AEStronglyMeasurable ξ ν) (n : ℕ)
    (h : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m) =>
      ‖(k : Lorentz.Vector)‖ ^ (n + 1) * ‖ξ k‖) ν) :
    Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m) =>
      ‖(k : Lorentz.Vector)‖ ^ n * ‖chiralBasis.equivFun (uSpinor c hm k.1 (ξ k))‖) ν := by
  refine (h.const_mul (2 / (m * c.val))).mono'
    (((aestronglyMeasurable_norm_orbit ν).pow n).mul
      (aestronglyMeasurable_chiralBasis_equivFun_uSpinor hm hξ).norm) (ae_of_all _ fun k => ?_)
  have hk : (k : Lorentz.Vector) ∈ massShell c m := by
    rw [massShell_eq_orbit_restMomentum hm]
    exact k.2
  rw [Real.norm_of_nonneg (by positivity), pow_succ]
  calc ‖(k : Lorentz.Vector)‖ ^ n * ‖chiralBasis.equivFun (uSpinor c hm k.1 (ξ k))‖
      ≤ ‖(k : Lorentz.Vector)‖ ^ n * (2 / (m * c.val) * ‖(k : Lorentz.Vector)‖ * ‖ξ k‖) :=
        mul_le_mul_of_nonneg_left (norm_chiralBasis_equivFun_uSpinor_le_mul_norm hm hk _)
          (by positivity)
    _ = _ := by ring

/-!

## G. Plane waves

-/

/-- The plane wave of a four-momentum `p` on the positive-energy mass shell, times the Dirac
spinor `u(p)` with spin state `ξ`, solves the Dirac equation for the mass `m`. -/
lemma diracOperator_planeWave_smul_uSpinor {ℏ : ℝ} (hℏ : ℏ ≠ 0) {p : Lorentz.Vector}
    (hp : p ∈ massShell c m) (ξ : EuclideanSpace ℂ (Fin 2)) :
    diracOperator ℏ (fun x => SpaceTime.planeWave ℏ p x • uSpinor c hm p ξ) =
      ((m * c.val : ℝ) : ℂ) • fun x => SpaceTime.planeWave ℏ p x • uSpinor c hm p ξ :=
  (diracOperator_planeWave_smul_eq_iff hℏ p _).2 (uSpinor_mem_momentumSpaceSolutions hm hp ξ)

end Dirac

end Fermion
