# Scratchpad: room temperature and room pressure superconductor

## Status

No Lean has been written for this goal. There is no `Challenge.lean`, and Physlib, PhyslibAlpha
and PhyslibFrontier have nothing on superconductivity.

## Reading of the goal

The goal asks for a material that can be made in a lab and is superconducting (zero DC resistance
and the Meissner effect) at about 293 K and 1 atm (≈ 0.1 MPa). An answer would be a composition, a
crystal structure and a synthesis route, with a reason to believe it superconducts there. No such
material is known.

## Why there is no `Challenge.lean`

A faithful statement, "some material that can be made in a lab superconducts at 293 K and 1 atm",
can't be written:

1. *A material*: Physlib has no model of nuclei and electrons with Coulomb interactions in the
   thermodynamic limit, and even basic properties of real materials (that the ground state is a
   crystal) are not theorems.
2. *Superconducting*: the microscopic definition is off-diagonal long-range order (ODLRO) [Yang
   1962]. It has never been proved for realistic interacting electrons, only in mean-field models
   such as the BCS functional [Hainzl et al. 2008], where pairing is built in.
3. *Can be made in a lab* is not a mathematical property, and many superconductors (the hydrides)
   are metastable, so a statement about the Gibbs state would miss them.

What can be written now is far weaker, e.g. "the BCS T_c formula exceeds 293 K for some
parameters" (trivial, free parameters) or the same for the McMillan formula (an empirical fit). A
challenge must not be weaker than the goal, so none was written. The goal itself can only be split
into precise sub-goals on PhyslibArena.

## Physics background (literature, not proved here)

- BCS [Bardeen, Cooper, Schrieffer 1957; Tinkham ch. 3], constant N(0), cut-off ħω_D, weak
  coupling N(0)V ≪ 1: Δ(0) = ħω_D / sinh(1/(N(0)V)); k_B T_c ≈ 1.13 ħω_D e^{−1/(N(0)V)};
  2Δ(0)/(k_B T_c) = 2π/e^γ ≈ 3.53.
- Eliashberg theory has no upper bound on T_c as λ grows; McMillan and Allen–Dynes fit its T_c
  [Allen, Dynes 1975]. Proposed bound k_B T_c ≤ A_max ħω̄ for phonon pairing [Esterlis et al. 2018];
  rigorous 2D bounds from superfluid stiffness, k_B T_c ≤ E_F/8 for one parabolic band [Hazra,
  Verma, Randeria 2019]. None rules out room temperature.
- Hydrides [Ashcroft 1968, 2004]: H₃S at 203 K near 150 GPa [Drozdov et al. 2015], LaH₁₀ near
  250 K at about 170 GPa [Drozdov et al. 2019]; not stable at room pressure.
- Record at room pressure: about 133–135 K, HgBa₂Ca₂Cu₃O₈₊δ [Schilling et al. 1993]; no accepted
  theory of cuprate T_c.
- The 2020 (carbonaceous sulfur hydride) and 2023 (N-doped lutetium hydride) Nature claims of
  room-temperature superconductivity were retracted.

## Tried and didn't work

- Writing `Challenge.lean`: see above.
- Adding the BCS zero-temperature gap equation under the `goal` task: library files must cite
  `docs/references.bib`, which has no superconductivity references, and that task can't change it.

## Next steps

1. Add BCS 1957, Tinkham and Hainzl et al. 2008 to `docs/references.bib` in a task that may change
   it.
2. Zero-temperature BCS gap equation, with a structure holding ħω_D, N(0) and V, e.g. in
   `PhyslibFrontier/CondensedMatter/BCS/` (Physlib has `CondensedMatter/`): for V > 0,
   1 = N(0)V ∫₀^{ħω_D} dξ / √(ξ² + Δ²) has exactly one solution Δ > 0, Δ = ħω_D / sinh(1/(N(0)V)).
   The integral is arsinh(ħω_D/Δ), so Mathlib's `Real.arsinh` and the fundamental theorem of
   calculus suffice.
3. Finite-temperature gap equation 1 = N(0)V ∫₀^{ħω_D} tanh(E/(2k_BT)) dξ / E, E = √(ξ² + Δ²):
   a solution Δ > 0 exists exactly below a unique T_c, and
   k_B T_c / (ħω_D e^{−1/(N(0)V)}) → 2e^γ/π at weak coupling.
4. London equations and the Meissner effect, building on Physlib's `Electromagnetism`.
5. Ginzburg–Landau theory, and its derivation from the BCS functional [Frank et al. 2012].

None of these says which real material reaches 293 K.

## References

- J. Bardeen, L. N. Cooper, J. R. Schrieffer, Phys. Rev. 108, 1175 (1957).
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed., Dover (2004), ch. 1 and 3.
- C. N. Yang, Rev. Mod. Phys. 34, 694 (1962).
- C. Hainzl, E. Hamza, R. Seiringer, J. P. Solovej, Commun. Math. Phys. 281, 349 (2008),
  https://arxiv.org/abs/math-ph/0703086.
- R. L. Frank, C. Hainzl, R. Seiringer, J. P. Solovej, J. Amer. Math. Soc. 25, 667 (2012),
  https://arxiv.org/abs/1102.4001.
- P. B. Allen, R. C. Dynes, Phys. Rev. B 12, 905 (1975).
- I. Esterlis, S. A. Kivelson, D. J. Scalapino, npj Quantum Materials 3, 59 (2018),
  https://arxiv.org/abs/1806.00488.
- T. Hazra, N. Verma, M. Randeria, Phys. Rev. X 9, 031049 (2019),
  https://arxiv.org/abs/1811.12428.
- N. W. Ashcroft, Phys. Rev. Lett. 21, 1748 (1968); Phys. Rev. Lett. 92, 187002 (2004).
- A. P. Drozdov et al., Nature 525, 73 (2015), https://arxiv.org/abs/1506.08190; Nature 569, 528
  (2019), https://arxiv.org/abs/1812.01561.
- A. Schilling, M. Cantoni, J. D. Guo, H. R. Ott, Nature 363, 56 (1993).
