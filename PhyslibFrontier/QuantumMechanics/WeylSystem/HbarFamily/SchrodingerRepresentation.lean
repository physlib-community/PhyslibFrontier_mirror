/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.DisplacedState
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Vacuum
public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.Basic
/-!

# The Schrödinger representation with Planck's constant

## i. Overview

In the quantum mechanics of a particle in `n` dimensions, the position operator `Q_j` multiplies a
wavefunction by `r_j`, and the momentum operator is `P_j = -iℏ∂_j`. The Weyl operator
`e^{i(q·Q + p·P)}` of a phase-space vector `(q, p)` then acts on a wavefunction `ψ` as
`r ↦ e^{iq·(r + ℏp/2)} ψ(r + ℏp)`. This is the Weyl operator `W_S(q, ℏp)` of the Schrödinger
representation with `ℏ = 1`, which is `weylOperator`.

For each value of `ℏ` these operators are a Weyl system for the form `ℏ • Space.symplecticForm n`.
So they form a `WeylSystem.HbarFamily`, the Schrödinger representation with Planck's constant. At
`ℏ = 1` it is `WeylSystem.schrodingerRepresentation`. The results on the classical limit of such
families therefore hold for the quantum mechanics of a particle. One of them is Dirac's
correspondence, `WeylSystem.HbarFamily.dirac_correspondence_poissonBracket`.

Take `n` harmonic oscillators with the energy `(Q² + P²)/2`. In their ground state, every position
and every momentum has the variance `|ℏ|/2`. So the ground state is quasi-free with covariance
`|ℏ| • Space.vacuumCovariance n`. Its wavefunction is a Gaussian of width `√|ℏ|`. Displaced to the
position `q` and the momentum `p`, it is a coherent state, a Gaussian wave packet centred at `q`
(Landsman, Section 4.2).
As `ℏ → 0` the wave packet becomes narrow. The expectation values of the Weyl operators in it tend
to the values of the classical plane waves at the phase-space point `(p, q)`. In this sense a
classical particle with a definite position and momentum is the limit of quantum wave packets.

Oscillators with other masses and frequencies have squeezed ground states, Gaussians with a
different width along each axis. More generally, a Bogoliubov transformation is a linear change of
coordinates of phase space that preserves the symplectic form. Each one gives a squeezed vacuum.

For `ℏ ≠ 0` the representation is also irreducible. This means that no closed subspace of `L²(ℝⁿ)`,
other than zero and the whole space, is preserved by all the Weyl operators. So the Weyl operators
applied to a ground state span a dense subspace. Hence a time evolution is fixed by its action on
the Weyl operators and on the ground state.

The time evolution of the quantum harmonic oscillator in this representation, and its classical
limit, are in the file
`PhyslibFrontier/QuantumMechanics/HarmonicOscillator/QuantumEvolution.lean`.

## ii. Key results

- `WeylSystem.HbarFamily.schrodingerRepresentation` : the Weyl operators `W_S(q, ℏp)` on `L²(ℝⁿ)`,
  for every value of `ℏ`.
- `WeylSystem.HbarFamily.schrodingerRepresentation_apply_ae` : their action on wavefunctions.
- `WeylSystem.HbarFamily.schrodingerRepresentation_isRegular` : each of these Weyl systems is
  regular.
- `WeylSystem.HbarFamily.schrodingerRepresentation_isIrreducible` : for `ℏ ≠ 0` each of these
  Weyl systems is irreducible.
- `WeylSystem.HbarFamily.exists_isQuasiFree_schrodingerRepresentation_compl₁₂` : for `ℏ ≠ 0` there
  are squeezed vacua, one for each Bogoliubov transformation.
- `WeylSystem.HbarFamily.exists_isQuasiFree_schrodingerRepresentation` : for `ℏ ≠ 0` there is a
  ground state, quasi-free with covariance `|ℏ| • Space.vacuumCovariance n`.
- `WeylSystem.HbarFamily.tendsto_inner_displacedState_schrodingerRepresentation` : the classical
  limit of the displaced ground states.

## iii. Table of contents

- A. The Schrödinger representation with Planck's constant
- B. Ground states
- C. The classical limit of the displaced ground states

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations with Planck's
  constant, and the operators `e^{i(a·X + b·P)}` on `L²(ℝⁿ)`). [ref: hall2013quantum]
* N. P. Landsman, Between classical and quantum, Section 4.2, equation (4.20) (the coherent
  states of a particle, Gaussian wave packets labelled by a phase-space point `(p, q)`),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S4.SS2. [ref: landsman_2005]
* N. P. Landsman, Between classical and quantum, Section 5.1, equation (5.3) (as `ℏ → 0`, the
  expectation value of a quantized observable in the coherent state at a phase-space point tends
  to the value of the classical observable at that point),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S5.E3. [ref: landsman_2005]
* K. Hepp, The classical limit for quantum mechanical correlation functions, Commun. Math. Phys. 35
  (1974), 265–277, abstract on p. 265 (the classical limit of products of Weyl operators in coherent
  states).
  https://projecteuclid.org/euclid.cmp/1103859623, https://doi.org/10.1007/BF01646348.
  [ref: hepp_1974]
* Wikipedia contributors, Coherent state, section The wavefunction of a coherent state (a
  coherent state of the harmonic oscillator is a displaced Gaussian wave packet).
  <https://en.wikipedia.org/wiki/Coherent_state#The_wavefunction_of_a_coherent_state>.
  [ref: wikipedia_coherent_state]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

namespace HbarFamily

open Complex Filter Topology MeasureTheory
open scoped InnerProductSpace

/-!

## A. The Schrödinger representation with Planck's constant

-/

/-- The Schrödinger representation of the Weyl relations with Planck's constant `ℏ` as a
parameter. Its Weyl operator at `ℏ` for the phase-space vector `(q, p)` is `W_S(q, ℏp)`, with
`W_S` the operator `weylOperator`. This is `e^{i(q·Q + p·P)}` for the position operators `Q` and
the momentum operators `P = -iℏ∂`. -/
noncomputable def schrodingerRepresentation (n : ℕ) :
    HbarFamily (Space.symplecticForm n) (SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n) where
  toWeylSystem ℏ := (WeylSystem.schrodingerRepresentation n).comp
    (LinearMap.prodMap LinearMap.id (ℏ • LinearMap.id)) fun x y => by
      simpa using Space.symplecticForm_smul_snd ℏ x y

variable {n : ℕ}

@[simp]
lemma schrodingerRepresentation_apply (ℏ : ℝ) (x : Space n × Space n) :
    schrodingerRepresentation n ℏ x = weylOperator (x.1, ℏ • x.2) := rfl

/-- At `ℏ = 1` the Weyl operators are those of the Schrödinger representation without Planck's
constant. -/
lemma schrodingerRepresentation_one_apply (x : Space n × Space n) :
    schrodingerRepresentation n 1 x = WeylSystem.schrodingerRepresentation n x := by
  simp

/-- With Planck's constant `ℏ`, the Weyl operator of the phase-space vector `x = (q, p)` acts on a
wavefunction `ψ` as `r ↦ e^{iq·(r + ℏp/2)} ψ(r + ℏp)`, for almost every position `r`. -/
lemma schrodingerRepresentation_apply_ae (ℏ : ℝ) (x : Space n × Space n)
    (ψ : SpaceDHilbertSpace n) :
    schrodingerRepresentation n ℏ x ψ =ᵐ[volume]
      fun r => cexp (⟪x.1, r + (1 / 2 : ℝ) • ℏ • x.2⟫_ℝ * I) * ψ (r + ℏ • x.2) :=
  weylOperator_apply_ae (x.1, ℏ • x.2) ψ

/-- For every value of Planck's constant `ℏ`, the Schrödinger representation is regular. So its
Weyl operators have field operators as generators. -/
lemma schrodingerRepresentation_isRegular (n : ℕ) (ℏ : ℝ) :
    (schrodingerRepresentation n ℏ).IsRegular := fun x ψ => by
  simpa [smul_comm ℏ] using WeylSystem.schrodingerRepresentation_isRegular n (x.1, ℏ • x.2) ψ

/-- For every `ℏ ≠ 0`, the Schrödinger representation with Planck's constant `ℏ` is
irreducible. -/
lemma schrodingerRepresentation_isIrreducible (n : ℕ) {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    (schrodingerRepresentation n ℏ).IsIrreducible := by
  have h := (isIrreducible_iff_inner_apply_eq_zero _).1
    (WeylSystem.schrodingerRepresentation_isIrreducible n)
  refine (isIrreducible_iff_inner_apply_eq_zero _).2 ⟨h.1, fun ψ φ hφ => h.2 ψ φ fun x => ?_⟩
  simpa [hℏ] using hφ (x.1, ℏ⁻¹ • x.2)

/-!

## B. Ground states

-/

/-- Let `g` be a Bogoliubov transformation, an invertible linear map of phase space that preserves
the symplectic form. For every `ℏ ≠ 0`, the Schrödinger representation with Planck's constant `ℏ`
has a squeezed vacuum for `g`. This is a quasi-free state whose covariance at a phase-space vector
`x` is `|ℏ|` times the vacuum covariance at `g x`. When `g` is a change to normal coordinates, this
is the ground state of oscillators with other masses and frequencies, as for the anisotropic
harmonic oscillator. -/
lemma exists_isQuasiFree_schrodingerRepresentation_compl₁₂ (n : ℕ) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (g : (Space n × Space n) ≃ₗ[ℝ] (Space n × Space n))
    (hg : ∀ x y, Space.symplecticForm n (g x) (g y) = Space.symplecticForm n x y) :
    ∃ Ω : SpaceDHilbertSpace n, (schrodingerRepresentation n ℏ).IsQuasiFree
      (|ℏ| • (Space.vacuumCovariance n).compl₁₂ g.toLinearMap g.toLinearMap) Ω := by
  have hc : √|ℏ| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hℏ)).ne'
  let D : Space n × Space n →ₗ[ℝ] Space n × Space n :=
    LinearMap.prodMap (√|ℏ| • LinearMap.id) ((ℏ / √|ℏ|) • LinearMap.id)
  let D' : Space n × Space n →ₗ[ℝ] Space n × Space n :=
    LinearMap.prodMap ((√|ℏ|)⁻¹ • LinearMap.id) ((√|ℏ| / ℏ) • LinearMap.id)
  let k := LinearMap.prodMap LinearMap.id (ℏ • LinearMap.id) ∘ₗ g.symm.toLinearMap ∘ₗ D'
  have hg' (x y : Space n × Space n) :
      Space.symplecticForm n (g.symm x) (g.symm y) = Space.symplecticForm n x y := by
    simpa using (hg (g.symm x) (g.symm y)).symm
  have hk (x y : Space n × Space n) :
      Space.symplecticForm n (k x) (k y) = Space.symplecticForm n x y := by
    have h₂ : ℏ * Space.symplecticForm n (D' x) (D' y) = Space.symplecticForm n x y := by
      simp only [D', LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Space.symplecticForm_apply, inner_smul_left, inner_smul_right, conj_trivial]
      field_simp
    exact (Space.symplecticForm_smul_snd ℏ (g.symm (D' x)) (g.symm (D' y))).trans (by rw [hg', h₂])
  have := (WeylSystem.schrodingerRepresentation_isIrreducible n).nontrivial
  obtain ⟨Ω, hΩ⟩ := exists_isQuasiFree_vacuumCovariance
    ((WeylSystem.schrodingerRepresentation_isRegular n).comp k hk)
  refine ⟨Ω, fun x => ?_⟩
  have hDD (u : Space n × Space n) : D' (D u) = u := by
    have h₁ : ℏ / √|ℏ| * (√|ℏ| / ℏ) = 1 := by field_simp
    simp [D, D', smul_smul, hc, h₁]
  have hsq : (ℏ / √|ℏ|) ^ 2 = |ℏ| := by
    rw [div_pow, Real.sq_sqrt (abs_nonneg ℏ), ← sq_abs, pow_two, mul_div_assoc,
      div_self (abs_ne_zero.2 hℏ), mul_one]
  have h := hΩ (D (g x))
  have hkx : k (D (g x)) = (x.1, ℏ • x.2) := by simp [k, hDD]
  have hnorm : Space.vacuumCovariance n (D (g x)) (D (g x)) =
      |ℏ| * Space.vacuumCovariance n (g x) (g x) := by
    simp only [D, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Space.vacuumCovariance_apply_self, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (abs_nonneg ℏ), hsq, mul_add]
  rw [comp_apply, hkx, hnorm] at h
  exact h

/-- For every `ℏ ≠ 0`, the Schrödinger representation with Planck's constant `ℏ` has a quasi-free
state with covariance `|ℏ| • Space.vacuumCovariance n`. This is the ground state of `n` harmonic
oscillators with the energy `(Q² + P²)/2`, for their position operators `Q` and momentum operators
`P`. -/
lemma exists_isQuasiFree_schrodingerRepresentation (n : ℕ) {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    ∃ Ω : SpaceDHilbertSpace n,
      (schrodingerRepresentation n ℏ).IsQuasiFree (|ℏ| • Space.vacuumCovariance n) Ω := by
  obtain ⟨Ω, h⟩ := exists_isQuasiFree_schrodingerRepresentation_compl₁₂ n hℏ
    (LinearEquiv.refl ℝ _) fun _ _ => rfl
  exact ⟨Ω, fun x => h x⟩

/-!

## C. The classical limit of the displaced ground states

-/

/-- Take quasi-free states `Ω ℏ` with covariance `|ℏ| • Space.vacuumCovariance n`, one for each
value of Planck's constant `ℏ`, and displace them to the position `q` and the momentum `p`. The
expectation value of the Weyl operator of the phase-space vector `x` then tends to the classical
plane wave `e^{i linearObservable x p q}` as `ℏ → 0`. This limit for coherent states is due to
Hepp (1974). -/
lemma tendsto_inner_displacedState_schrodingerRepresentation {Ω : ℝ → SpaceDHilbertSpace n}
    (hΩ : ∀ ℏ : ℝ, ℏ ≠ 0 →
      (schrodingerRepresentation n ℏ).IsQuasiFree (|ℏ| • Space.vacuumCovariance n) (Ω ℏ))
    (x : Space n × Space n) (p q : Space n) :
    Tendsto (fun ℏ : ℝ => ⟪(schrodingerRepresentation n).displacedState ℏ (p, -q) (Ω ℏ),
        schrodingerRepresentation n ℏ x
          ((schrodingerRepresentation n).displacedState ℏ (p, -q) (Ω ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (cexp (I * ClassicalMechanics.linearObservable x p q))) :=
  tendsto_inner_displacedState_apply_displacedState_linearObservable _ hΩ x p q

open ClassicalMechanics in
/-- In the Schrödinger representation there is a family of quasi-free states with vacuum
covariance whose displacements recover the classical plane-wave bracket from the mean Weyl
commutator divided by `iℏ` as the reduced Planck constant `ℏ` tends to zero. -/
lemma exists_tendsto_inner_displacedState_scaledCommutator_schrodingerRepresentation (n : ℕ) :
    ∃ Ω : ℝ → SpaceDHilbertSpace n,
      (∀ ℏ : ℝ, ℏ ≠ 0 →
        (schrodingerRepresentation n ℏ).IsQuasiFree (|ℏ| • Space.vacuumCovariance n) (Ω ℏ)) ∧
      ∀ (x y : Space n × Space n) (p q : Space n),
        Tendsto (fun ℏ : ℝ =>
          let W := schrodingerRepresentation n
          let χ := W.displacedState ℏ (p, -q) (Ω ℏ)
          ⟪χ, W.scaledCommutator ℏ x y χ⟫_ℂ)
          (𝓝[≠] 0) (𝓝 (complexPoissonBracket (fun r s => cexp (I * linearObservable x r s))
            (fun r s => cexp (I * linearObservable y r s)) p q)) := by
  have hex (ℏ : ℝ) : ∃ Ω : SpaceDHilbertSpace n, ℏ ≠ 0 →
      (schrodingerRepresentation n ℏ).IsQuasiFree (|ℏ| • Space.vacuumCovariance n) Ω := by
    by_cases h : ℏ = 0
    · exact ⟨0, fun hn => (hn h).elim⟩
    obtain ⟨Ω, hΩ⟩ := exists_isQuasiFree_schrodingerRepresentation n h
    exact ⟨Ω, fun _ => hΩ⟩
  choose Ω hΩ using hex
  exact ⟨Ω, hΩ, tendsto_inner_displacedState_scaledCommutator_linearObservable _ hΩ⟩

end HbarFamily

end WeylSystem

end QuantumMechanics
