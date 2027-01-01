# Quasi-free states: scratchpad

Reference: Dereziński, math-ph/0511030, Section 9.1 (bosonic quasi-free vectors, (9.70),
Theorems 9.2–9.4). Convention there and here: `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` and
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`, so `Var Φ(y) = η(y, y)/2`. With this normalisation Dereziński's
Thm 9.3(1) is off by a factor 2: the two-point function is `(η(x, y) + η(y, x))/4 + iω(x, y)/2`,
and the sharp bound is `|ω(x, y)| ≤ √η(x, x) √η(y, y)` (his 9.3(2) has an extra factor 2).

## Done: bosons (`QuantumMechanics/WeylSystem/`)

- `IsQuasiFree/`: `Basic.lean` (definition, overlaps, regularity, Bogoliubov transformations,
  GNS uniqueness), `Generator.lean` (field operators and two-point function),
  `UncertaintyRelation.lean`, `WickRule.lean` (Weyl and field forms), `Vacuum.lean` (vacuum,
  squeezed vacua, squeeze operator), `IsKMSOnWeylOperators.lean` (KMS exactly at Bose–Einstein
  occupation), `ThermalCovariance.lean` (cold limit).
- `ArakiWoods.lean`: finite Araki–Woods representations as `comp` of a Weyl system on the doubled
  phase space; `IsFreeEvolution.lean`: free evolution and one group for both sides.
- Covariances are in `SpaceAndTime/Space/`.
- Useful general lemmas: `LinearMap.BilinForm.apply_sum_sum`, `Fin.sum_univ_sum_Ioi_succ`,
  `WickContraction.sum_prod_mul_prod_uncontracted_succ`. Don't add a wrapper for the derivative
  of `t ↦ e^{tc}`; use Mathlib's `hasDerivAt_exp_smul_const`.

## Done: fermions (`QuantumMechanics/CARSystem/`)

- `IsQuasiFree.lean`, `TwoPointFunction.lean`: signed Wick recursion, covariance bound, vacuum
  criteria. `OfAnnihilation.lean`: occupation states of finitely many modes.
- `ArakiWyssTwoPointFunction.lean`, `ArakiWyssMap.lean`, `LeftArakiWyss.lean`: finite left
  Araki–Wyss fields.
- `ParityOperator.lean`: `parityOperator` of finitely many modes, anticommutes with all fields
  and fixes the vacuum. `KleinTransform.lean`: fields `I Γ B(x)`, same correlations in a
  `Γ`-invariant vector. `RightArakiWyss.lean`: right fields, commutation with the left ones, Wick
  rule, two-point function (conjugate of the left one) and left–right correlation.
- `TransverseFieldIsingChain/SiteCARSystem.lean` realizes both sides on a doubled chain.

## Next steps

1. Cyclicity of the doubled vacuum for `0 < ρ_i < 1` (fermions: Dereziński Thm 43) and for
   `ρ_i > 0` (bosons, Thm 9.4 (6)); then that each side has the other as its commutant.
2. Araki–Woods and Araki–Wyss for infinitely many modes, on a general one-particle space.
3. The converse in Thm 9.2 ((1) ⇒ (2)): a state whose moments obey Wick's rule is quasi-free. This
   needs `⟨Ψ, W(y)Ψ⟩` from the moments, e.g. from the convergent series of `‖Φ(y)ⁿΨ‖`.
4. Quasi-free states as states on `WeylAlgebra` (Physlib `ProbabilisticTheory.State` needs a
   `PartialOrder`/`StarOrderedRing` on the algebra), then `IsKMSState` for the thermal state.
   In an irreducible Weyl system a quasi-free state should be unique up to a phase (needs Schur's
   lemma, which the library does not have).
5. Fermionic analogues of the bosonic results: GNS uniqueness and unitary implementation of
   Bogoliubov transformations; the KMS property of free thermal states.
6. Example in the Schrödinger representation: the Gaussian ground state wavefunction (check
   first what `WeylSystem/HbarFamily/SchrodingerRepresentation.lean` already proves).
