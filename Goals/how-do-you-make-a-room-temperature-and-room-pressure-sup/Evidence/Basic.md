# Evidence: how do you make a room temperature and room pressure superconductor?

## Summary

Nothing about this goal is proved in Lean yet, and there is no `Challenge.lean`. This file explains
why: the goal is an open question in experimental and theoretical physics, and its answer would be a
recipe for a material, not a mathematical statement. The file records what is known, why a faithful
Lean statement can't be written with today's library or today's physics, and which precise parts of
the theory of superconductivity could be formalised first. Those parts are steps towards the goal,
not the goal itself.

## Reading of the goal

The goal asks for a way to make a material that is superconducting at room temperature
(T ≈ 293 K) and room pressure (p ≈ 1 atm ≈ 0.1 MPa). Superconducting means the two defining
properties: zero DC electrical resistance, and the Meissner effect (a weak magnetic field is
expelled from the bulk). It also asks that the material can actually be made in a lab. The goal
names two things the answer needs: the theory of superconductors, and knowledge of what can be built
in a lab.

The answer would be a composition, a crystal structure and a way to synthesise it, together with a
reason to believe it superconducts at 293 K and 1 atm. No such material is known.

## Why there is no `Challenge.lean`

A faithful challenge would say: "there is a material, which can be made in a lab, that is
superconducting at 293 K and 1 atm". Every part of that sentence is missing from the library, and
most parts are missing from mathematical physics as well.

1. **A material.** From first principles a material is a system of nuclei and electrons with Coulomb
   interactions, taken in the thermodynamic limit. Physlib has no such model. Even with one, the
   basic properties of real materials are not mathematical theorems: it is not proved, for example,
   that the ground state of such a system forms a crystal.
2. **Superconducting.** The accepted microscopic definition is off-diagonal long-range order
   (ODLRO) of the two-electron reduced density matrix [Yang 1962]. Zero resistance and the Meissner
   effect follow from it. For realistic interacting electrons, ODLRO has never been proved in any
   model at any temperature. It is proved only in mean-field models such as the BCS functional
   [Hainzl et al. 2008], where pairing is built into the model.
3. **Can be made in a lab.** This is not a mathematical property. Many superconductors, including
   the hydrides below, are metastable: they are not the equilibrium state at the conditions where
   they are used, and whether they can be made depends on kinetics and on synthesis routes. A
   statement about the thermal equilibrium (Gibbs) state would miss these materials.

Any Lean statement that can be written now would be a much weaker or different statement. Examples
are "some choice of parameters makes the BCS formula for T_c exceed 293 K" (true and trivial, since
the formula has free parameters) or "the McMillan formula exceeds 293 K for some λ, μ*, θ_D" (an
empirical fit, not a material). The challenge must not be weaker than the goal, so no
`Challenge.lean` is written.

## What physics says now

These are facts from the literature, not results proved here.

- **BCS theory** [Bardeen, Cooper, Schrieffer 1957; Tinkham, Chapter 3]. For phonon-mediated pairing
  with a constant density of states N(0) at the Fermi level, an attraction V acting within the Debye
  energy ħω_D of the Fermi surface, and weak coupling N(0)V ≪ 1:
  - the zero-temperature gap is Δ(0) = ħω_D / sinh(1/(N(0)V)) ≈ 2ħω_D e^{−1/(N(0)V)};
  - the critical temperature is k_B T_c ≈ (2e^γ/π) ħω_D e^{−1/(N(0)V)} ≈ 1.13 ħω_D e^{−1/(N(0)V)},
    where γ is Euler's constant;
  - so 2Δ(0)/(k_B T_c) = 2π/e^γ ≈ 3.53, independently of the material.

  T_c is a fraction of the phonon energy scale, suppressed exponentially at weak coupling. This is
  why the search for high T_c looks for light atoms (high ω_D) and strong electron–phonon coupling.
- **Strong coupling.** Eliashberg theory replaces N(0)V by the electron–phonon coupling λ and adds
  the Coulomb pseudopotential μ*; the McMillan and Allen–Dynes formulas fit its T_c
  [Allen, Dynes 1975]. Within Eliashberg theory T_c has no upper bound as λ grows. Esterlis,
  Kivelson and Scalapino argue that the theory breaks down at large λ, and propose a bound
  k_B T_c ≤ A_max ħω̄ on phonon-mediated T_c, where ħω̄ is a typical phonon energy and A_max is a
  dimensionless number [Esterlis et al. 2018]. In two dimensions there are rigorous upper bounds on
  T_c from the superfluid stiffness, for any pairing mechanism; for a single parabolic band,
  k_B T_c ≤ E_F/8 [Hazra, Verma, Randeria 2019]. None of these bounds rules out room temperature.
- **Hydrogen.** Ashcroft proposed that metallic hydrogen [Ashcroft 1968], and later hydrogen-rich
  alloys [Ashcroft 2004], should have high T_c because of the light proton. This was confirmed under
  pressure: H₃S superconducts at 203 K [Drozdov et al. 2015], at about 150 GPa, and LaH₁₀ at about
  250 K near 170 GPa [Drozdov et al. 2019]. That is close to room temperature, but at more than a
  million atmospheres. These phases are not stable at room pressure.
- **Room pressure.** The highest established T_c at room pressure is about 133–135 K, in the cuprate
  HgBa₂Ca₂Cu₃O₈₊δ [Schilling et al. 1993]. The cuprates are not described by BCS–Eliashberg
  phonon theory, and there is no accepted theory of their T_c.
- **Claims of room-temperature superconductivity** have so far not stood. The two Nature papers
  reporting room-temperature superconductivity in a carbonaceous sulfur hydride (2020) and in
  nitrogen-doped lutetium hydride (2023) were both retracted.

So the honest answer to the goal is that nobody knows yet. The two main routes being studied are
hydrogen-rich compounds that stay metastable at room pressure, and unconventional (non-phonon)
pairing with a high superfluid stiffness.

## What could be formalised first

These would be real steps towards the theory the goal says is needed. Each is precise and
provable, and each is a statement about a model, not about a real material.

1. **BCS gap equation at zero temperature**, in the model with constant N(0), cut-off ħω_D and
   attraction V > 0: 1 = N(0)V ∫₀^{ħω_D} dξ / √(ξ² + Δ²) has exactly one solution Δ > 0, namely
   Δ = ħω_D / sinh(1/(N(0)V)). The integral is arsinh(ħω_D/Δ), so this needs only Mathlib's
   `Real.arsinh` and the fundamental theorem of calculus.
2. **BCS critical temperature**: the finite-temperature gap equation
   1 = N(0)V ∫₀^{ħω_D} tanh(E/(2k_BT)) dξ / E, with E = √(ξ² + Δ²), has a solution Δ > 0 exactly
   below a unique T_c, and k_B T_c / (ħω_D e^{−1/(N(0)V)}) → 2e^γ/π at weak coupling. Together with
   step 1 this gives the universal ratio 2Δ(0)/(k_B T_c) → 2π/e^γ.
3. **London equations** for the electromagnetic field in a superconductor, and their consequence,
   the Meissner effect: a static magnetic field decays into the bulk over the penetration depth
   λ_L. These could build on Physlib's `Electromagnetism`.
4. **Ginzburg–Landau theory** near T_c, and later its rigorous derivation from the BCS functional
   [Frank, Hainzl, Seiringer, Solovej 2012].

None of these says anything about which real material reaches 293 K.

## The general direction

The project's general direction on the Lamb shift is about atomic physics, and does not bear on
this goal.

## References

- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of Superconductivity*, Phys. Rev. 108, 1175
  (1957). The gap and T_c formulas.
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed., Dover (2004), Chapter 3 (BCS theory) and
  Chapter 1 (London equations).
- C. N. Yang, *Concept of off-diagonal long-range order and the quantum phases of liquid He and of
  superconductors*, Rev. Mod. Phys. 34, 694 (1962). The definition of superconducting order.
- C. Hainzl, E. Hamza, R. Seiringer, J. P. Solovej, *The BCS functional for general pair
  interactions*, Commun. Math. Phys. 281, 349 (2008), https://arxiv.org/abs/math-ph/0703086.
  Rigorous existence of a BCS gap and a critical temperature.
- R. L. Frank, C. Hainzl, R. Seiringer, J. P. Solovej, *Microscopic derivation of Ginzburg–Landau
  theory*, J. Amer. Math. Soc. 25, 667 (2012), https://arxiv.org/abs/1102.4001.
- P. B. Allen, R. C. Dynes, *Transition temperature of strong-coupled superconductors reanalyzed*,
  Phys. Rev. B 12, 905 (1975).
- I. Esterlis, S. A. Kivelson, D. J. Scalapino, *A bound on the superconducting transition
  temperature*, npj Quantum Materials 3, 59 (2018), https://arxiv.org/abs/1806.00488.
- T. Hazra, N. Verma, M. Randeria, *Upper bounds on the superfluid stiffness and superconducting
  T_c: applications to twisted-bilayer graphene and ultra-cold Fermi gases*, Phys. Rev. X 9, 031049
  (2019), https://arxiv.org/abs/1811.12428.
- N. W. Ashcroft, *Metallic hydrogen: a high-temperature superconductor?*, Phys. Rev. Lett. 21, 1748
  (1968).
- N. W. Ashcroft, *Hydrogen dominant metallic alloys: high temperature superconductors?*,
  Phys. Rev. Lett. 92, 187002 (2004).
- A. P. Drozdov, M. I. Eremets, I. A. Troyan, V. Ksenofontov, S. I. Shylin, *Conventional
  superconductivity at 203 kelvin at high pressures in the sulfur hydride system*, Nature 525, 73
  (2015), https://arxiv.org/abs/1506.08190.
- A. P. Drozdov et al., *Superconductivity at 250 K in lanthanum hydride under high pressures*,
  Nature 569, 528 (2019), https://arxiv.org/abs/1812.01561.
- A. Schilling, M. Cantoni, J. D. Guo, H. R. Ott, *Superconductivity above 130 K in the
  Hg–Ba–Ca–Cu–O system*, Nature 363, 56 (1993).

## Status

**Done.**
- This change: wrote this file. It explains why the goal can't be stated faithfully in Lean, sums up
  what is known (BCS theory, Eliashberg theory and proposed bounds on T_c, the high-pressure
  hydrides, the record T_c at room pressure, the retracted claims), and lists precise parts of the
  theory of superconductivity that could be formalised. No Lean was added.

**Tried and didn't work.**
- Writing `Challenge.lean`. Every candidate statement that can be written is either an open problem
  far beyond current mathematical physics (ODLRO at 293 K in a Coulomb system that models a real,
  synthesisable material) or much weaker than the goal (a free-parameter formula exceeding 293 K).
  The reasons are in "Why there is no `Challenge.lean`".
- Adding the BCS zero-temperature gap equation (step 1 above) to the library in this change. Library
  files must cite their references through `docs/references.bib`, which has no superconductivity
  references, and the `goal` task can't change that file.

**Next steps.**
1. Whoever maintains the goal may want to split it into precise sub-goals that can be formalised,
   for example the BCS critical temperature and the ratio 2Δ(0)/(k_B T_c) = 2π/e^γ, or the Meissner
   effect from the London equations. The goal text itself can only be changed on PhyslibArena.
2. Add the references above (BCS 1957, Tinkham, Hainzl et al. 2008) to `docs/references.bib`, in a
   task that may change it. Then add the zero-temperature BCS gap equation, step 1 of "What could be
   formalised first", with a structure holding ħω_D, N(0) and V, in a new folder such as
   `PhyslibFrontier/CondensedMatter/BCS/`, next to Physlib's `CondensedMatter/ManyBody/`.
3. Then step 2, the critical temperature, and step 3, the London equations and the Meissner effect.
