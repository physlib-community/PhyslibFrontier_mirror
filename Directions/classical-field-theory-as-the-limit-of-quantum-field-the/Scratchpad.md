# Classical limit of QFT and QM: scratchpad

## Approach

Treat Planck's constant `ℏ` as a real parameter: Weyl systems / CCR systems for the form `ℏ • ω`
(at `Constants.ℏ` the physical theory, `ℏ → 0` the classical limit). The phase space `V` is either a
particle's phase space (QM) or a space of test functions of a free field (QFT), so the Weyl-system
results serve both. Classical side: Physlib's `ClassicalMechanics.poissonBracket` (real-valued,
argument order `f p q`, momentum first).

## Done

- `WeylSystem/Basic.lean`: commutator `[W(x), W(y)] = -2i sin(ω(x,y)/2) W(x+y)`, group
  commutator `e^{-iω(x,y)}`, exact commutativity for the zero form (`ℏ = 0`), `norm_apply_le_one`,
  `norm_smul_apply_le` (`‖c • W(x)‖ ≤ ‖c‖`), and `inner_apply_apply_apply`
  (`⟨W(y) ψ, W(x) W(y) ψ⟩ = e^{iω(y,x)} ⟨ψ, W(x) ψ⟩`).
- `PhyslibFrontier/QuantumMechanics/WeylSystem/HbarFamily/Basic.lean` (moved there from
  `WeylSystem/HbarFamily.lean` when the folder `HbarFamily/` was made): the structure
  `WeylSystem.HbarFamily ω A`, with one field `toWeylSystem : ∀ ℏ : ℝ, WeylSystem (ℏ • ω) A` and a
  `CoeFun` through it (so `W ℏ x` is the Weyl operator at `ℏ`), and for it in a C*-algebra:
  commutators `→ 0` and group commutators `→ 1` as `ℏ → 0`, and `dirac_correspondence`,
  `(iℏ)⁻¹(W ℏ x * W ℏ y - W ℏ y * W ℏ x) → -ω(x,y) W ℏ (x+y)`;
  `dirac_correspondence_poissonBracket` states it with Physlib's Poisson bracket for a particle.
  Later `ℏ`-limit results for Weyl systems should be stated for `HbarFamily` (a similar structure
  could be defined for `CCRSystem`). Docstrings there write the operators as `W ℏ x`, to match
  the Lean code.
- For `ℏ • ω` alternating, use Mathlib's `LinearMap.BilinForm.IsAlt.smul` (`hω.smul ℏ`).
- `PhyslibFrontier/ClassicalMechanics/HamiltonianMechanics/LinearObservable.lean`: the linear
  observable `⟪a, q⟫ + ⟪b, p⟫` and its Poisson bracket `⟪a, b'⟫ - ⟪b, a'⟫`.
- Classical states as limits, `WeylSystem/HbarFamily/DisplacedState.lean`: for a family on a
  Hilbert space, `W.displacedState ℏ ξ Ψ = W ℏ (ℏ⁻¹ • ξ) Ψ` (the displacement operator
  `e^{iA(ξ)/ℏ}`). Exact: `⟨W ℏ x⟩` in it is `e^{iω(ξ,x)} ⟨Ψ, W ℏ x Ψ⟩`. For `Ψ ℏ` quasi-free with
  covariance `|ℏ| • η` (all `ℏ ≠ 0`): `⟨W ℏ x⟩ → e^{iω(ξ,x)}` on `𝓝[≠] 0`, and the same for
  products `(List.ofFn fun i => W ℏ (x i)).prod` with limit `∏ i, e^{iω(ξ, x i)}`. Particle
  version: `ξ = (p, -q)` is the point with momentum `p` and position `q`, and
  `Space.symplecticForm n (p, -q) x = ClassicalMechanics.linearObservable x p q`. The classical
  value of `A_cl(x)` at a point `ξ` of an abstract phase space is `ω(ξ, x)`.
- A concrete family, `WeylSystem/HbarFamily/SchrodingerRepresentation.lean`:
  `HbarFamily.schrodingerRepresentation n`, with `W ℏ (q, p) = weylOperator (q, ℏ • p)`
  (`Q = r`, `P = -iℏ∂`), built with `WeylSystem.comp` along `(q, p) ↦ (q, ℏ p)`. Regular for every
  `ℏ`. For `ℏ ≠ 0` it has a quasi-free ground state with covariance
  `|ℏ| • Space.vacuumCovariance n` (`exists_isQuasiFree_schrodingerRepresentation`, from the vacuum
  of `W_S` in coordinates rescaled by `√|ℏ|`), and the displaced ground states have the classical
  limit (`tendsto_inner_displacedState_schrodingerRepresentation`).

## Notes

- `HbarFamily` asks for a Weyl system at every real `ℏ`, negative ones too. This is why the
  covariances above are `|ℏ| • η`. A general Weyl system for `ω` only gives one for `ℏ ≥ 0`, by
  `x ↦ W(√ℏ x)`. For the particle, `(q, p) ↦ (q, ℏ p)` works for every `ℏ`.
- A proof of `(W.comp f hf).IsRegular` by `IsRegular.comp _ _` cannot find `hf` by unification.
  Give `f` and `hf`, or prove regularity pointwise with `simpa`.
- References: N. P. Landsman, Between classical and quantum (arXiv:quant-ph/0506082, readable on
  ar5iv), Section 4.2 (coherent states) and Sections 5.1 and 5.2 (the limit `ℏ → 0` of expectation
  values in coherent states, and of the dynamics; 5.2 credits Hepp 1974). The web tool could not
  read Project Euclid pages or arXiv PDFs.

## Next steps

1. Exact Dirac correspondence for CCR systems: for `S : CCRSystem (ℏ • Space.symplecticForm n) 𝒜`,
   `[S x, S y] = iℏ {A_cl(x), A_cl(y)} • 1` (e.g. a lemma in `CCRSystem/Basic.lean` or a new
   `CCRSystem/ClassicalLimit.lean`), and the same for the Schrödinger field operators with `ℏ`.
2. More on classical states: the mean of the field operator `WeylSystem.generator` in a displaced
   state is `ω(ξ, x)` and its variance is `|ℏ| η(x, x)/2 → 0`; the displaced ground state of
   `HbarFamily.schrodingerRepresentation` as an explicit Gaussian wave packet.
3. Ehrenfest-type dynamics: for quadratic Hamiltonians (harmonic oscillator, free Klein–Gordon field)
   the Heisenberg evolution of `W(x)` is `W(T_t x)` with `T_t` the classical flow; relate `T_t` to
   Physlib's classical harmonic oscillator / `ClassicalFieldTheory/KleinGordon`. With
   `displacedState` this gives that a coherent state follows the classical trajectory.
4. Field theory proper: a Weyl system on the test-function space of the free scalar field, and its
   `ℏ → 0` limit giving the classical Klein–Gordon Poisson brackets; coherent states of the field
   as displaced vacua, with limit the classical field configuration.
5. Complex-valued plane-wave Poisson bracket `{e^{iA_cl(x)}, e^{iA_cl(y)}}` is only explained in
   docs (Physlib's bracket is real-valued); formalize via real and imaginary parts if needed.
