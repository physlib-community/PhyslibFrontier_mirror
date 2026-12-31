/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.USpinor
/-!

# The Dirac spinors `v(p)` of a moving massive antiparticle

## i. Overview

A massive particle of spin one-half at rest has the Dirac spinors `(ξ, ξ)`, for a two-component spin
state `ξ` in `ℂ²`. Boosted to the four-momentum `p`, they are the spinors `u(p)`
(`Fermion.Dirac.uSpinor`), which solve the Dirac equation `p̸ u = m c u`. Here `m` is the mass and
`c` the speed of light. The other half of the Dirac spinors at rest, `(η, -η)` for `η` in `ℂ²`,
solve the equation `p̸ v = -m c v` with the opposite sign of the mass. Boosted to `p` by the
standard boost `Lorentz.ISL2C.standardBoost`, they are the spinors `v(p)`. Up to normalization,
these are the `v(p)` of Peskin and Schroeder, section 3.3. In quantum field theory
these describe the antiparticles. We call them `Fermion.Dirac.vSpinor c hm p η`, with `hm` the
proof that the mass `m` is positive. They are linear in `η`.

The chirality `γ⁵`, which is Physlib's `Fermion.Dirac.gamma5`, is minus one on the left-handed
and plus one on the dual right-handed component. It commutes with every Lorentz transformation and
anticommutes with the slash `p̸`. We define `v(p)` as `-γ⁵ u(p)`, with the same two-component
spinor. Then `v(p)` is the boost of `(η, -η)` from rest, and solves `p̸ v = -m c v`. Write `B` for
the matrix of the standard boost at `p`. Then

  `v(p) = (B η, -B⁻¹ η)`.

Peskin and Schroeder write `v(p) = (√(p·σ) η, -√(p·σ̄) η)`, which this is up to the factor
`√(m c)`. Every solution of `p̸ v = -m c v` at `p` is `v(p)` for exactly one `η`. A rotation of the
frame turns `v(p)` into the spinor at the rotated momentum, with `η` turned by the same `SU(2)`
matrix. So the two-component spinor turns as a spin state, as for `u(p)`.

Write `‖η‖²` for the squared norm `η†η`. The left-handed and dual right-handed components of
`v(p)` overlap in `-‖η‖²`, so the Lorentz scalar `v̄ v` is `-2 ‖η‖²`. The density `v†v` is
`2 p⁰ / (m c)` times `‖η‖²`, as for `u(p)`. Also `ū v = 0` for every `u(p)` and `v(p)` at the
same four-momentum `p`. So the particle and antiparticle spinors are orthogonal for the
Lorentz-invariant product of Dirac spinors.

Parity acts on Dirac spinors by the gamma matrix `γ⁰`, which exchanges the two components. Write
`p̃` for the parity-reflected four-momentum `LorentzGroup.parity • p`. The standard boost at `p̃`
is `B⁻¹`. So `γ⁰ v(p) = (-B⁻¹ η, B η)` is minus the spinor `v(p̃)` with the same two-component
spinor. In contrast, `γ⁰ u(p) = u(p̃)` has no sign. So a particle and its antiparticle have
opposite intrinsic parity. Finally `u†(p) v(p̃) = 0`. This orthogonality is the one used to
expand the Dirac Hamiltonian in particles and antiparticles.

Charge conjugation exchanges particles and antiparticles. In Lean it is
`Fermion.Dirac.chargeConjugation`, the antilinear map `u ↦ -i γ² u*`. It maps `u(p)` with spin
state `ξ` to `v(p)` with the two-component spinor `-ε ξ*`. Here `ξ*` is the complex conjugate
`star ξ`. The matrix `ε` is the spinor metric `Fermion.metricRaw`, which equals `i σ²`. This is
Peskin and Schroeder's
`v(p) = -i γ² (u(p))*` with the flipped spin state `-i σ² ξ*`. Conversely, charge conjugation
maps `v(p)` with two-component spinor `η` to `u(p)` with spin state `ε η*`.

For four-momentum `p` on the positive-energy shell and positive reduced Planck constant `ℏ`,
the antiparticle wave of four-momentum `-p` has negative frequency. The plane wave
of the reversed four-momentum `-p` times `v(p)` solves the Dirac equation
`Fermion.Dirac.diracOperator` for the mass `m`. Charge conjugation conjugates the phase of a plane
wave. So it maps the particle plane wave of four-momentum `p` to the antiparticle plane wave
of `-p` with the flipped spin state, and back. Add a particle plane wave to its charge
conjugate. The sum is its own charge conjugate. This is the Majorana condition. This Majorana
plane wave also solves the Dirac equation.

## ii. Key results

- `Fermion.Dirac.vSpinor` : the Dirac spinor of a moving massive antiparticle.
- `Fermion.Dirac.vSpinor_apply_eq_rep` : it is the boost from rest of the Dirac spinor `(η, -η)`.
- `Fermion.Dirac.vSpinor_mem_momentumSpaceSolutions` : it solves the Dirac equation with the mass
  `-m`.
- `Fermion.Dirac.existsUnique_vSpinor_eq` : every solution for the mass `-m` is the spinor of
  exactly one two-component spinor.
- `Fermion.Dirac.vSpinor_apply_eq_mk` : its form `(B η, -B⁻¹ η)`, with `B` the standard boost.
- `Fermion.Dirac.rep_vSpinor_apply` : rotations turn it into the spinor at the rotated momentum
  with the rotated two-component spinor.
- `Fermion.Dirac.star_left_dotProduct_dualRight_vSpinor` : its two components overlap in
  `-‖η‖²`, so `v̄ v = -2 ‖η‖²`.
- `Fermion.Dirac.star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_vSpinor` :
  `v†v = 2 p⁰ / (m c) ‖η‖²`.
- `star_left_dotProduct_dualRight_add_star_dualRight_dotProduct_left_uSpinor_vSpinor` : the
  particle and antiparticle spinors are orthogonal, `ū v = 0`. The name, in `Fermion.Dirac`, is
  given without its namespace to fit on the line.
- `Fermion.Dirac.gamma_inl_zero_vSpinor_apply` : parity, `γ⁰`, turns `v(p)` into minus `v(p̃)` at
  the parity-reflected four-momentum. So particle and antiparticle have opposite intrinsic parity.
- `star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor_vSpinor_parity_smul` :
  the particle spinor at `p` and the antiparticle spinor at `p̃` are orthogonal, `u†(p) v(p̃) = 0`.
  The name is in `Fermion.Dirac`.
- `Fermion.Dirac.chargeConjugation_uSpinor_apply` : charge conjugation maps `u(p)` with spin state
  `ξ` to `v(p)` with `-(metricRaw *ᵥ star ξ)`, at the same four-momentum `p`.
- `Fermion.Dirac.chargeConjugation_vSpinor_apply` : charge conjugation maps `v(p)` with `η` to
  `u(p)` with `metricRaw *ᵥ star η`, at the same four-momentum `p`.
- `Fermion.Dirac.diracOperator_planeWave_neg_smul_vSpinor` : the plane wave of `-p` times `v(p)`
  solves the Dirac equation.
- `Fermion.Dirac.chargeConjugation_planeWave_smul_uSpinor` : charge conjugation maps the particle
  plane wave of `p` to the antiparticle plane wave of `-p` with the flipped spin state.
- `Fermion.Dirac.chargeConjugation_planeWave_neg_smul_vSpinor` : charge conjugation maps the
  antiparticle plane wave of `-p` to the particle plane wave of `p`.
- `chargeConjugation_planeWave_smul_uSpinor_add_planeWave_neg_smul_vSpinor` : the sum of a
  particle plane wave and its charge conjugate is its own charge conjugate. The name is in
  `Fermion.Dirac`.
- `diracOperator_planeWave_smul_uSpinor_add_planeWave_neg_smul_vSpinor` : the sum of a particle
  plane wave and its charge conjugate solves the Dirac equation. The name is in `Fermion.Dirac`.

## iii. Table of contents

- A. The Dirac spinors of a moving antiparticle
- B. The explicit form
- C. Rotations
- D. Normalization and orthogonality
- E. Parity
- F. Charge conjugation
- G. Plane waves of particles and antiparticles

## iv. References

* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  sections 2–3, eq. (9), p. 615 (the relativistic wave equation of the electron and its
  four-component spinor solutions).
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6>. [ref: dirac_1928]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, the solutions
  `v(p) = (√(p·σ) η, -√(p·σ̄) η)` of the Dirac equation with negative frequency, their
  normalization `v̄ v = -2 m η†η`, and the orthogonality `ū v = 0`. [ref: peskin_schroeder_qft]
* Steane, An introduction to spinors, section VI, the text after Table IV: the Dirac spinors with
  `ϕ_R = -χ_L` at rest cover the other half of the states, and are interpreted as antiparticles.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.T4>. [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.5, for the
  orthogonality `u†(p) v(p̃) = 0` of particle and antiparticle spinors at opposite momenta, and
  section 3.6, for parity on Dirac fields and the relation `v(p̃) = -γ⁰ v(p)`.
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, Parity (physics), section Quantum field theory, for the opposite
  intrinsic parity of fermions and antifermions.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_field_theory>.
  [ref: wikipedia_parity_physics]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for charge
  conjugation `v(p) = -i γ² (u(p))*` and the flipped spin state `-i σ² ξ*`.
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, C-symmetry, section Charge conjugation in the chiral basis, for charge
  conjugation in Weyl components.
  <https://en.wikipedia.org/wiki/C-symmetry#Charge_conjugation_in_the_chiral_basis>.
  [ref: wikipedia_c_symmetry]
* Wikipedia contributors, C-symmetry, section Majorana condition, for fields equal to their own
  charge conjugate. <https://en.wikipedia.org/wiki/C-symmetry#Majorana_condition>.
  [ref: wikipedia_c_symmetry]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, for the
  negative-frequency solutions `v(p) e^{+i p·x}` of the Dirac equation. [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector Lorentz.ISL2C Matrix PauliMatrix

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The Dirac spinors of a moving antiparticle

-/

/-- The Dirac spinor `v(p)` of an antiparticle of positive mass `m` with four-momentum `p` and
two-component spinor `η` in `ℂ²`. Here `c` is the speed of light. It is minus the chirality `γ⁵`,
which is `gamma5`, applied to the spinor `u(p)` with the same two-component spinor. So it is the
Dirac spinor `(η, -η)` at rest, boosted to `p` by the standard boost. It depends linearly on
`η`. -/
noncomputable def vSpinor (c : SpeedOfLight) (hm : 0 < m) (p : Lorentz.Vector) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] Dirac :=
  -(gamma5 ∘ₗ uSpinor c hm p)

variable (hm : 0 < m) {p : Lorentz.Vector}

/-- The Dirac spinor `v(p)` with two-component spinor `η` is minus the chirality `γ⁵`, which is
`gamma5`, applied to the Dirac spinor `u(p)` with the same two-component spinor. -/
lemma vSpinor_apply (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    vSpinor c hm p η = -gamma5 (uSpinor c hm p η) := rfl

/-- The Dirac spinor `v(p)` with two-component spinor `η` is the standard boost at `p` applied to
the Dirac spinor `(η, -η)` at rest. -/
lemma vSpinor_apply_eq_rep (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    vSpinor c hm p η = rep (standardBoost c hm p) ⟨⟨η.ofLp⟩, ⟨-η.ofLp⟩⟩ := by
  rw [vSpinor_apply, uSpinor_apply, ← mul_apply_eq_comp gamma5,
    ← rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp, gamma5_apply_mk, ← map_neg, neg_mk,
    neg_neg, DualRightHandedWeyl.neg_mk]

/-- At rest, the Dirac spinor with two-component spinor `η` is `(η, -η)`. -/
@[simp]
lemma vSpinor_restMomentum (η : EuclideanSpace ℂ (Fin 2)) :
    vSpinor c hm (restMomentum c m) η = ⟨⟨η.ofLp⟩, ⟨-η.ofLp⟩⟩ := by
  rw [vSpinor_apply_eq_rep, standardBoost_restMomentum, map_one, one_apply_eq_self]

/-- For a four-momentum `p` on the positive-energy mass shell, the Dirac spinor `v(p)` solves the
Dirac equation with the opposite sign of the mass, `p̸ v = -m c v`. Here `m` is the mass and `c`
the speed of light. -/
lemma vSpinor_mem_momentumSpaceSolutions (hp : p ∈ massShell c m)
    (η : EuclideanSpace ℂ (Fin 2)) : vSpinor c hm p η ∈ momentumSpaceSolutions c (-m) p :=
  Submodule.neg_mem _ (gamma5_apply_mem_momentumSpaceSolutions_neg_iff.mpr
    (uSpinor_mem_momentumSpaceSolutions hm hp η))

/-- For a four-momentum `p` on the positive-energy mass shell, every solution `v` of the Dirac
equation `p̸ v = -m c v` is the Dirac spinor `v(p)` of exactly one two-component spinor. Here `m`
is the mass and `c` the speed of light. The two-component spinor is the spin state of the
spinor `u(p)` equal to `-γ⁵ v`, where `γ⁵` is the chirality `gamma5`. -/
lemma existsUnique_vSpinor_eq (hp : p ∈ massShell c m) {v : Dirac}
    (hv : v ∈ momentumSpaceSolutions c (-m) p) :
    ∃! η : EuclideanSpace ℂ (Fin 2), vSpinor c hm p η = v := by
  have hu : -gamma5 v ∈ momentumSpaceSolutions c m p := by
    have h := gamma5_apply_mem_momentumSpaceSolutions_neg_iff.mpr hv
    rw [neg_neg] at h
    exact Submodule.neg_mem _ h
  have key (η : EuclideanSpace ℂ (Fin 2)) :
      vSpinor c hm p η = v ↔ uSpinor c hm p η = -gamma5 v := by
    rw [vSpinor_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, map_neg, gamma5_gamma5_apply, neg_neg]
    · rw [h, map_neg, gamma5_gamma5_apply, neg_neg]
  simp_rw [key]
  exact existsUnique_uSpinor_eq hm hp hu

/-!

## B. The explicit form

-/

/-- The Dirac spinor `v(p)` with two-component spinor `η` has left-handed component `B η` and dual
right-handed component `-B⁻¹ η`. Here `B` is the matrix of the standard boost at the
four-momentum `p`. -/
lemma vSpinor_apply_eq_mk (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    vSpinor c hm p η = ⟨⟨(standardBoost c hm p).1 *ᵥ η.ofLp⟩,
      ⟨-(((standardBoost c hm p)⁻¹).1 *ᵥ η.ofLp)⟩⟩ := by
  rw [vSpinor_apply, uSpinor_apply_eq_mk, gamma5_apply_mk, neg_mk, neg_neg,
    DualRightHandedWeyl.neg_mk]

/-- The left-handed component of the Dirac spinor `v(p)` is that of the Dirac spinor `u(p)` with
the same two-component spinor `η`. -/
lemma vSpinor_apply_left (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    (vSpinor c hm p η).left = (uSpinor c hm p η).left := by
  rw [vSpinor_apply_eq_mk, uSpinor_apply_eq_mk]

/-- The dual right-handed component of the Dirac spinor `v(p)` is minus that of the Dirac spinor
`u(p)` with the same two-component spinor `η`. -/
lemma vSpinor_apply_dualRight (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    (vSpinor c hm p η).dualRight = -(uSpinor c hm p η).dualRight := by
  rw [vSpinor_apply_eq_mk, uSpinor_apply_eq_mk, DualRightHandedWeyl.neg_mk]

/-- Let `q` be the rest momentum and `p` a four-momentum on the positive-energy mass shell. Write
`s` for `√⟪p + q, p + q⟫ₘ`. The Dirac spinor `v(p)` with two-component spinor `η` is
`(X η / s, -X̄ η / s)`. Here `X = Lorentz.Vector.toHermitianMatrix (p + q)` and
`X̄ = ∑ μ, (p + q) μ • σ μ` are the matrices `(p + q)⁰ ∓ (p⃗ + q⃗)·σ⃗` of `p + q`. Up to the factor
`√(m c)`, this is Peskin and Schroeder's `v(p) = (√(p·σ) η, -√(p·σ̄) η)`. Here `m` is the mass and
`c` the speed of light. -/
lemma vSpinor_apply_of_mem_massShell (hp : p ∈ massShell c m) (η : EuclideanSpace ℂ (Fin 2)) :
    vSpinor c hm p η =
      ⟨⟨((((√⟪p + restMomentum c m, p + restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹) •
          Lorentz.Vector.toHermitianMatrix (p + restMomentum c m)) *ᵥ η.ofLp⟩,
        ⟨-(((((√⟪p + restMomentum c m, p + restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹) •
          ∑ μ, (p + restMomentum c m : Lorentz.Vector) μ • σ μ) *ᵥ η.ofLp)⟩⟩ := by
  rw [vSpinor_apply_eq_mk, coe_standardBoost hm hp, coe_standardBoost_inv hm hp]

/-!

## C. Rotations

-/

/-- Let `R` be a rotation, an element of the lifted little group `SU(2)` of the rest momentum.
Let `p` be a four-momentum on the positive-energy mass shell. Then `rep R` turns the Dirac spinor
`v(p)` with two-component spinor `η` into the Dirac spinor at the rotated momentum
`toLorentzGroup R • p`. Its two-component spinor is `η` turned by `R`, as for `u(p)`. -/
lemma rep_vSpinor_apply {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) (restMomentum c m)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (hp : p ∈ massShell c m) (η : EuclideanSpace ℂ (Fin 2)) :
    rep R (vSpinor c hm p η) = vSpinor c hm (Lorentz.SL2C.toLorentzGroup R • p)
      (spinOneHalfRepresentation c m ⟨R, hR⟩ η) := by
  rw [vSpinor_apply, vSpinor_apply, map_neg, ← mul_apply_eq_comp (rep R),
    rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp, rep_uSpinor_apply hm hR hp]

/-!

## D. Normalization and orthogonality

-/

/-- The left-handed component `ψ` and the dual right-handed component `χ` of the Dirac spinor
`v(p)` with two-component spinor `η` overlap in `ψ†χ = -‖η‖²`, at every four-momentum `p`. Here
`‖η‖²` is the squared norm of `η`. So the Lorentz scalar `v̄ v = ψ†χ + χ†ψ` is `-2 ‖η‖²`, with the
opposite sign to `ū u`. -/
lemma star_left_dotProduct_dualRight_vSpinor (p : Lorentz.Vector)
    (η : EuclideanSpace ℂ (Fin 2)) :
    star (vSpinor c hm p η).left.val ⬝ᵥ (vSpinor c hm p η).dualRight.val =
      -((‖η‖ ^ 2 : ℝ) : ℂ) := by
  rw [vSpinor_apply_left, vSpinor_apply_dualRight, DualRightHandedWeyl.val_neg, dotProduct_neg,
    star_left_dotProduct_dualRight_uSpinor]

/-- Let `p` be a four-momentum on the positive-energy mass shell. The Dirac spinor `v(p)` with
two-component spinor `η` has the density `v†v = 2 p⁰ / (m c) ‖η‖²`. Here `‖η‖²` is the squared
norm of `η`, `m` the mass and `c` the speed of light. It is the same as for `u(p)`, since the two
spinors differ only in the sign of the dual right-handed component. -/
lemma star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_vSpinor
    (hp : p ∈ massShell c m) (η : EuclideanSpace ℂ (Fin 2)) :
    star (vSpinor c hm p η).left.val ⬝ᵥ (vSpinor c hm p η).left.val +
        star (vSpinor c hm p η).dualRight.val ⬝ᵥ (vSpinor c hm p η).dualRight.val =
      ((2 * p.timeComponent / (m * c.val) * ‖η‖ ^ 2 : ℝ) : ℂ) := by
  rw [vSpinor_apply_left, vSpinor_apply_dualRight, DualRightHandedWeyl.val_neg, star_neg,
    neg_dotProduct, dotProduct_neg, neg_neg,
    star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor hm hp]

/-- The particle and antiparticle spinors at the same four-momentum `p` are orthogonal. Take the
Dirac spinor `u(p)` with spin state `ξ` and the Dirac spinor `v(p)` with two-component spinor `η`.
Write `ψ_u`, `χ_u` and `ψ_v`, `χ_v` for their left-handed and dual right-handed components. Then
`ū v = ψ_u†χ_v + χ_u†ψ_v` is zero. The proof uses that the standard boost is Hermitian. -/
lemma star_left_dotProduct_dualRight_add_star_dualRight_dotProduct_left_uSpinor_vSpinor
    (p : Lorentz.Vector) (ξ η : EuclideanSpace ℂ (Fin 2)) :
    star (uSpinor c hm p ξ).left.val ⬝ᵥ (vSpinor c hm p η).dualRight.val +
        star (uSpinor c hm p ξ).dualRight.val ⬝ᵥ (vSpinor c hm p η).left.val = 0 := by
  rw [vSpinor_apply_eq_mk, uSpinor_apply_eq_mk]
  simp only
  rw [dotProduct_neg, star_coe_standardBoost_mulVec_dotProduct_coe_standardBoost_inv_mulVec,
    star_coe_standardBoost_inv_mulVec_dotProduct_coe_standardBoost_mulVec, neg_add_cancel]

/-!

## E. Parity

-/

/-- Parity maps the Dirac spinor `v(p)` with two-component spinor `η` to minus the Dirac spinor at
the parity-reflected four-momentum with the same two-component spinor. On Dirac spinors, parity
acts by the gamma matrix `γ⁰`, which is `gamma (Sum.inl 0)`. The sign is the opposite of that for
`u(p)`. -/
lemma gamma_inl_zero_vSpinor_apply (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    gamma (Sum.inl 0) (vSpinor c hm p η) =
      -vSpinor c hm ((LorentzGroup.parity : LorentzGroup 3) • p) η := by
  rw [vSpinor_apply_eq_mk, vSpinor_apply_eq_mk, gamma_inl_zero_apply, standardBoost_parity_smul,
    inv_inv, neg_mk, LeftHandedWeyl.neg_mk, DualRightHandedWeyl.neg_mk, neg_neg]

/-- The particle spinor `u(p)` with spin state `ξ` and the antiparticle spinor `v(p̃)` with
two-component spinor `η` at the parity-reflected four-momentum `p̃` are orthogonal,
`u†(p) v(p̃) = 0`. -/
lemma star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor_vSpinor_parity_smul
    (p : Lorentz.Vector) (ξ η : EuclideanSpace ℂ (Fin 2)) :
    star (uSpinor c hm p ξ).left.val ⬝ᵥ
        (vSpinor c hm ((LorentzGroup.parity : LorentzGroup 3) • p) η).left.val +
      star (uSpinor c hm p ξ).dualRight.val ⬝ᵥ
        (vSpinor c hm ((LorentzGroup.parity : LorentzGroup 3) • p) η).dualRight.val = 0 := by
  rw [vSpinor_apply_eq_mk, uSpinor_apply_eq_mk, standardBoost_parity_smul, inv_inv]
  simp only
  rw [dotProduct_neg, star_coe_standardBoost_mulVec_dotProduct_coe_standardBoost_inv_mulVec,
    star_coe_standardBoost_inv_mulVec_dotProduct_coe_standardBoost_mulVec, add_neg_cancel]

/-!

## F. Charge conjugation

-/

/-- Charge conjugation maps the particle spinor `u(p)` at the four-momentum `p` with spin state
`ξ` to the antiparticle spinor `v(p)` at the same four-momentum with the flipped spin state
`-(metricRaw *ᵥ star ξ)`, built from the spinor metric `metricRaw` and the complex conjugate
`star ξ`. -/
lemma chargeConjugation_uSpinor_apply (p : Lorentz.Vector) (ξ : EuclideanSpace ℂ (Fin 2)) :
    chargeConjugation (uSpinor c hm p ξ) =
      vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp))) := by
  rw [uSpinor_apply, chargeConjugation_rep_apply, vSpinor_apply_eq_rep, chargeConjugation_mk,
    neg_neg]

/-- Charge conjugation maps the antiparticle spinor `v(p)` at the four-momentum `p` with
two-component spinor `η` to the particle spinor `u(p)` at the same four-momentum with the spin
state `metricRaw *ᵥ star η`, built from the spinor metric `metricRaw` and the complex conjugate
`star η`. -/
lemma chargeConjugation_vSpinor_apply (p : Lorentz.Vector) (η : EuclideanSpace ℂ (Fin 2)) :
    chargeConjugation (vSpinor c hm p η) =
      uSpinor c hm p (WithLp.toLp 2 (metricRaw *ᵥ star η.ofLp)) := by
  rw [vSpinor_apply_eq_rep, chargeConjugation_rep_apply, uSpinor_apply, chargeConjugation_mk]
  simp only [star_neg, mulVec_neg, neg_neg]

/-!

## G. Plane waves of particles and antiparticles

-/

open SpaceTime

variable {ℏ : ℝ}

/-- For a four-momentum `p` on the positive-energy mass shell, the plane wave of the reversed
four-momentum `-p` times the antiparticle spinor `v(p)` solves the Dirac equation for the mass
`m`. -/
lemma diracOperator_planeWave_neg_smul_vSpinor (hℏ : ℏ ≠ 0) (hp : p ∈ massShell c m)
    (η : EuclideanSpace ℂ (Fin 2)) :
    diracOperator ℏ (fun x => planeWave ℏ (-p) x • vSpinor c hm p η) =
      ((m * c.val : ℝ) : ℂ) • fun x => planeWave ℏ (-p) x • vSpinor c hm p η :=
  (diracOperator_planeWave_neg_smul_eq_iff hℏ p _).2 (vSpinor_mem_momentumSpaceSolutions hm hp η)

/-- Charge conjugation maps a particle plane wave to the antiparticle plane wave with reversed
four-momentum and flipped spin. -/
lemma chargeConjugation_planeWave_smul_uSpinor (p : Lorentz.Vector)
    (ξ : EuclideanSpace ℂ (Fin 2)) :
    (fun x => chargeConjugation (planeWave ℏ p x • uSpinor c hm p ξ)) =
      fun x => planeWave ℏ (-p) x • vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp))) :=
  by rw [chargeConjugation_planeWave_smul, chargeConjugation_uSpinor_apply]

/-- Charge conjugation maps an antiparticle plane wave to the particle plane wave with reversed
four-momentum and flipped spin. -/
lemma chargeConjugation_planeWave_neg_smul_vSpinor (p : Lorentz.Vector)
    (η : EuclideanSpace ℂ (Fin 2)) :
    (fun x => chargeConjugation (planeWave ℏ (-p) x • vSpinor c hm p η)) =
      fun x => planeWave ℏ p x • uSpinor c hm p (WithLp.toLp 2 (metricRaw *ᵥ star η.ofLp)) := by
  rw [chargeConjugation_planeWave_smul, chargeConjugation_vSpinor_apply, neg_neg]

/-- The sum of the particle plane wave of four-momentum `p` and its charge conjugate, the
antiparticle plane wave of `-p`, is its own charge conjugate. -/
lemma chargeConjugation_planeWave_smul_uSpinor_add_planeWave_neg_smul_vSpinor
    (p : Lorentz.Vector) (ξ : EuclideanSpace ℂ (Fin 2)) (x : SpaceTime) :
    chargeConjugation (planeWave ℏ p x • uSpinor c hm p ξ +
        planeWave ℏ (-p) x • vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp)))) =
      planeWave ℏ p x • uSpinor c hm p ξ +
        planeWave ℏ (-p) x • vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp))) := by
  rw [map_add, congrFun (chargeConjugation_planeWave_smul_uSpinor hm p ξ) x,
    congrFun (chargeConjugation_planeWave_neg_smul_vSpinor hm p _) x, add_comm]
  simp only [star_neg, mulVec_neg, metricRaw_mulVec_star_metricRaw_mulVec_star, neg_neg]

/-- For a four-momentum `p` on the positive-energy mass shell, the sum of the particle plane wave of
`p` with spin state `ξ` and its charge conjugate, the antiparticle plane wave of `-p`, solves the
Dirac equation for the mass `m`. -/
lemma diracOperator_planeWave_smul_uSpinor_add_planeWave_neg_smul_vSpinor (hℏ : ℏ ≠ 0)
    (hp : p ∈ massShell c m) (ξ : EuclideanSpace ℂ (Fin 2)) :
    diracOperator ℏ (fun x => planeWave ℏ p x • uSpinor c hm p ξ +
        planeWave ℏ (-p) x • vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp)))) =
      ((m * c.val : ℝ) : ℂ) • fun x => planeWave ℏ p x • uSpinor c hm p ξ +
        planeWave ℏ (-p) x • vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp))) := by
  have hu : ∀ i : Fin 2, ![uSpinor c hm p ξ,
      vSpinor c hm p (WithLp.toLp 2 (-(metricRaw *ᵥ star ξ.ofLp)))] i ∈
        momentumSpaceSolutions c m (![p, -p] i) :=
    Fin.forall_fin_two.2 ⟨uSpinor_mem_momentumSpaceSolutions hm hp ξ, by
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, momentumSpaceSolutions_neg] using
        vSpinor_mem_momentumSpaceSolutions hm hp _⟩
  have h := diracOperator_sum_planeWave_smul_eq_smul hℏ Finset.univ ![p, -p] fun i _ => hu i
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end Dirac

end Fermion
