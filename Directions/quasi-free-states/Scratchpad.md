# Quasi-free states: scratchpad

Reference: Dereziński, math-ph/0511030, Section 9.1 (bosonic quasi-free vectors, (9.70),
Theorems 9.2–9.4). Convention there and here: `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` and
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`, so `Var φ(y) = η(y, y)/2`. With this normalisation Dereziński's
Thm 9.3(1) is off by a factor 2: the two-point function is `(η(x, y) + η(y, x))/4 + iω(x, y)/2`,
and the sharp bound is `|ω(x, y)| ≤ √η(x, x) √η(y, y)` (his 9.3(2) has an extra factor 2).

## Done

- `QuantumMechanics/WeylSystem/IsQuasiFree.lean`: `WeylSystem.IsQuasiFree W η Ψ` (vector states of
  a Weyl system on a Hilbert space with Gaussian Weyl expectation values). Normalisation,
  `η(y, y) ≥ 0`, uniqueness of `η(y, y)`, overlaps `⟨W(x) Ψ, W(y) Ψ⟩` from `η`, coordinate change
  (`comp`), Bogoliubov transformations (`of_comp`), existence of a quasi-free vacuum (from
  `VacuumProjection.lean`) and of squeezed vacua for every symplectic `S`
  (`exists_isQuasiFree_vacuumCovariance_compl₁₂`).
- Same file, section C: two-point function as a difference-quotient limit
  (`tendsto_inner_apply_smul_sub_apply_smul_sub`: `t⁻² ⟨W(tx)Ψ - Ψ, W(ty)Ψ - Ψ⟩ →
  (η(x,y)+η(y,x))/4 + iω(x,y)/2`), Robertson–Schrödinger relation
  `robertson_schrodinger_uncertainty`, and Heisenberg `heisenberg_uncertainty`.
- `SpaceAndTime/Space/VacuumCovariance.lean`: `Space.vacuumCovariance n`, `q·q' + p·p'` on
  `Space n × Space n`, with its diagonal and symmetry.

## Next steps

1. Quasi-free ⇒ regular (Dereziński Thm 9.1): `‖W(tx)Ψ - Ψ‖² = 2(1 - e^{-t²η(x,x)/4})`, then
   cyclic-subspace argument (needs `W(y)` applied to `Ψ` spanning a dense set, or restrict to the
   cyclic subspace).
2. Two-point function with field operators: `Ψ ∈ dom WeylSystem.generator x` and
   `⟨φ(x)Ψ, φ(y)Ψ⟩ = (η(x,y)+η(y,x))/4 + iω(x,y)/2`. Showing `Ψ` is in the domain needs the
   difference quotient `(W(tx)Ψ - Ψ)/(it)` to be Cauchy; its overlaps are computable from
   `inner_apply_smul_sub_apply_smul_sub`-style formulas with two different times.
3. Wick's rule (Thm 9.2): odd moments vanish, even moments are sums over pairings.
4. Quasi-free states as states on `WeylAlgebra` (Physlib `ProbabilisticTheory.State` needs a
   `PartialOrder`/`StarOrderedRing` on the algebra), and GNS uniqueness: two cyclic quasi-free
   vectors with the same covariance give unitarily equivalent representations
   (`norm_linearCombination_apply_eq` is the key input).
5. Free thermal states: covariance `coth(β/2)·‖·‖²`; realise via the Araki–Woods representation
   (Thm 9.4), then Araki–Wyss for CAR.
6. Fermionic quasi-free states for `CARSystem` (Section 9.2 onward).
7. Example in the Schrödinger representation: the Gaussian ground state wavefunction.
