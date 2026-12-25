# Classical integrable systems: notes for writers

Reference: A. Torrielli, Lectures on Classical Integrability, arXiv:1606.02946 (`[ref: torrielli2016integrability]`). Section and equation numbers below are from it.

## Done

Liouville integrable systems (§2.1, eq. (2.3)):

- `ClassicalMechanics/HamiltonianMechanics/LiouvilleIntegrable/Basic.lean`: the structure `LiouvilleIntegrableOn H U`, for a Hamiltonian `H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ` (read `H p q`, as Physlib's `poissonBracket`) on an open dense domain `U`. Its conserved quantities `conservedQuantity i` are indexed by `ι`, Poisson-commute with `H` and with each other on `U`, and have linearly independent phase-space gradients there. Proved: each is conserved along Hamiltonian trajectories in `U` (`deriv_conservedQuantity_eq_zero` for `Time`, `conservedQuantity_eq_along_trajectory` on a real interval), `mono` for smaller domains, and `ofOneDegreeOfFreedom`.
- `ClassicalMechanics/HarmonicOscillator/LiouvilleIntegrable.lean`: Physlib's `HarmonicOscillator` is Liouville integrable on `{0}ᶜ` (`liouvilleIntegrable`), since its Hamiltonian is stationary only at the equilibrium (`gradient_hamiltonian_eq_zero_iff`).

Notes:

- The Hamiltonian is not required to be one of the conserved quantities, only to Poisson-commute with them. This is what the anisotropic oscillator needs, where `H = ∑ F_μ`.
- `ι` is in `Type`, not `Type*`: Physlib's `hamiltonEqOp` only takes spaces in `Type`.
- Files on integrability go under `ClassicalMechanics/HamiltonianMechanics/`, since they build on its Poisson bracket; examples go in the folder of their system.
- PhyslibAlpha has its own `LiouvilleIntegrableOn` (it asks that the Hamiltonian be one of the conserved quantities). It can't be imported here; nothing in Physlib itself covers integrability.

## Next, not started

1. Common level sets of the conserved quantities, in `ClassicalMechanics/HamiltonianMechanics/LiouvilleIntegrable/LevelSet.lean`: a trajectory that starts on a level set stays on it (the first claim of the Arnold–Liouville theorem). `conservedQuantity_eq_along_trajectory` does the work.
2. The anisotropic oscillator `F_μ = (p_μ² + ω_μ² q_μ²)/2` on `EuclideanSpace ℝ ι`, eq. (2.17), as a Liouville integrable system with `H = ∑ F_μ`, on the domain where no `(p_μ, q_μ)` vanishes.
3. Action–angle variables of the harmonic oscillator (§2.2, eqs. (2.23)–(2.32)): the action `I = H/ω`, the angle as the polar angle of phase space, `{θ, I} = 1`, `H = ω I`, and `θ` linear in time.
4. Jacobi identity for `poissonBracket` (a TODO in Physlib), then Poisson's theorem: the bracket of two conserved quantities is conserved.
5. The Arnold–Liouville theorem itself (compact connected level sets are tori, action–angle coordinates). Needs level sets as manifolds; far off.
6. Lax pairs (§3.1): `dL/dt = [M, L]`, eq. (3.1), and conservation of `tr Lⁿ`, eq. (3.2).
7. KdV (§5): the equation `∂ₜφ + ∂ₓ³φ − 6φ∂ₓφ = 0`, eq. (5.1), its one-soliton solution, eq. (5.2), its Lax pair, eq. (5.3), then inverse scattering and the Gel'fand–Levitan–Marchenko equation, eq. (5.12).
