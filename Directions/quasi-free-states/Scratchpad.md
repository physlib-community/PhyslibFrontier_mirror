# Quasi-free states: scratchpad

Reference: Dereziński, math-ph/0511030, Section 9.1 (bosonic quasi-free vectors, (9.70),
Theorems 9.2–9.4). Convention there and here: `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` and
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`, so `Var φ(y) = η(y, y)/2`.

## Done

- `QuantumMechanics/WeylSystem/IsQuasiFree.lean`: `WeylSystem.IsQuasiFree W η Ψ` (vector states of
  a Weyl system on a Hilbert space with Gaussian Weyl expectation values). Normalisation,
  `η(y, y) ≥ 0`, uniqueness of `η(y, y)`, overlaps `⟨W(x) Ψ, W(y) Ψ⟩` from `η`, coordinate change
  (`comp`), Bogoliubov transformations (`of_comp`), existence of a quasi-free vacuum (from
  `VacuumProjection.lean`) and of squeezed vacua for every symplectic `S`
  (`exists_isQuasiFree_vacuumCovariance_compl₁₂`).
- `SpaceAndTime/Space/VacuumCovariance.lean`: `Space.vacuumCovariance n`, `q·q' + p·p'` on
  `Space n × Space n`, with its diagonal and symmetry.

## Next steps

1. Covariance bound `|ω(x, y)| ≤ 2 √η(x, x) √η(y, y)` (Dereziński Thm 9.3(2)). Possible route
   without field operators: positivity of the Gram matrix of `Ψ, W(s x) Ψ, W(t y) Ψ`, then small
   `s, t`. Or use `WeylSystem.generator` from `Generator.lean`.
2. Two-point function `⟨Ψ, φ(x) φ(y) Ψ⟩ = η(x, y) + (i/2) ω(x, y)` for symmetric `η`, with
   `φ = WeylSystem.generator` (needs regularity: quasi-free ⇒ regular, Thm 9.1).
3. Wick's rule (Thm 9.2): odd moments vanish, even moments are sums over pairings.
4. Quasi-free states as states on `WeylAlgebra` (Physlib `ProbabilisticTheory.State` needs a
   `PartialOrder`/`StarOrderedRing` on the algebra), and GNS uniqueness: two cyclic quasi-free
   vectors with the same covariance give unitarily equivalent representations
   (`norm_linearCombination_apply_eq` is the key input).
5. Free thermal states: covariance `coth(β/2)·‖·‖²`; realise via the Araki–Woods representation
   (Thm 9.4), then Araki–Wyss for CAR.
6. Fermionic quasi-free states for `CARSystem` (Section 9.2 onward).
7. Example in the Schrödinger representation: the Gaussian ground state wavefunction.
