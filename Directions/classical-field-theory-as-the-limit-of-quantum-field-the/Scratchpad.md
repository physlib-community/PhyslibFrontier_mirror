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
  `norm_smul_apply_le` (`‖c • W(x)‖ ≤ ‖c‖`).
- `PhyslibFrontier/QuantumMechanics/WeylSystem/HbarFamily.lean`: the structure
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

## Next steps

1. Exact Dirac correspondence for CCR systems: for `S : CCRSystem (ℏ • Space.symplecticForm n) 𝒜`,
   `[S x, S y] = iℏ {A_cl(x), A_cl(y)} • 1` (e.g. a lemma in `CCRSystem/Basic.lean` or a new
   `CCRSystem/ClassicalLimit.lean`), and the same for the Schrödinger field operators with `ℏ`.
2. Classical states as limits: coherent states `W_ℏ(ξ/√ℏ)`-type families whose expectation values
   `⟨W_ℏ(x)⟩` tend to the classical plane wave `e^{iA_cl(x)}(ξ)` at a phase-space point `ξ`
   (quasi-free states in `WeylSystem/IsQuasiFree.lean` may help).
3. Ehrenfest-type dynamics: for quadratic Hamiltonians (harmonic oscillator, free Klein–Gordon field)
   the Heisenberg evolution of `W(x)` is `W(T_t x)` with `T_t` the classical flow; relate `T_t` to
   Physlib's classical harmonic oscillator / `ClassicalFieldTheory/KleinGordon`.
4. Field theory proper: a Weyl system on the test-function space of the free scalar field, and its
   `ℏ → 0` limit giving the classical Klein–Gordon Poisson brackets.
5. Complex-valued plane-wave Poisson bracket `{e^{iA_cl(x)}, e^{iA_cl(y)}}` is only explained in
   docs (Physlib's bracket is real-valued); formalize via real and imaginary parts if needed.
