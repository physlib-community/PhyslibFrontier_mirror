# Scratchpad: CCR, CAR and Weyl algebras

## State of the challenge

| Part | State | Where |
| --- | --- | --- |
| 1 `PolynomialCCRAlgebraExists` | proved | `PolynomialCCRAlgebra.existsUnique_lift` |
| 2 `CARAlgebraExists` | proved | `CARAlgebra.existsUnique_lift`, `CARSystem.exists_fockSpaceMajoranaRepresentation` |
| 3 `WeylAlgebraExistsUnique` | open | only `WeylSystem.IsCCRAlgebra` exists |
| 4 `SchrodingerCCR` | proved | `Operators/SchrodingerRepresentationField.lean` |
| 5 `SchrodingerWeyl` | proved | `WeylSystem/SchrodingerRepresentation.lean` |
| 6 `StoneTheorem` | proved | `WeylSystem.isSelfAdjoint_generator` |
| 7 `StoneVonNeumann` | open | |

Terms for `Solution.lean`, each checked against its part; write the file once every part is proved:
- parts 1 and 2: the terms given in `Evidence/Basic.md`;
- part 4: `⟨fun _ r s x y => schrodingerRepresentationFieldCLM_smul_add_smul r s x y,
  fun _ x => schrodingerRepresentationFieldOperator_isSymmetric x,
  fun _ x y => schrodingerRepresentationFieldCLM_commutation x y⟩`;
- part 5:
  `fun n => ⟨WeylSystem.schrodingerRepresentation n, fun x => WeylSystem.schrodingerRepresentation_apply x,
  WeylSystem.schrodingerRepresentation_isRegular n, WeylSystem.schrodingerRepresentation_isIrreducible n,
  fun x => WeylSystem.generator_schrodingerRepresentation x⟩`;
- part 6: `fun _ _ _ _ hω _ _ _ _ W hW x => W.isSelfAdjoint_generator x hω hW`.

## Latest change

Part 2, complete. `CARAlgebra V` completes `PolynomialCARAlgebra V` in the universal norm. The nonzero
representation is explicit, on `FermionicFockSpace ι` = ℓ²(finite subsets of ι), with Jordan–Wigner signs.
Two new pieces are not specific to the CAR algebra:
- `Mathematics/ForMathlib/CStarAlgebra/Completion.lean`: the completion of a pre-C*-algebra is a C*-algebra,
  and continuous *-homomorphisms extend to it. Part 3 can use it;
- `CARSystem.ofHilbertBasis`: a CAR system from self-adjoint γ_i with {γ_i, γ_j} = 2δ_ij. Finite
  superpositions are in `CARSystem.ofOrthonormal`.

## Tried, and what was learned

- e^{itΦ} can't be written directly: Physlib has no functional calculus for unbounded self-adjoint
  operators, and its `UnitaryOneParameterGroup` covers only norm-continuous groups. Hence the
  generator formulation.
- Stating CAR uniqueness as "any two generated C*-algebras are isomorphic" is false in odd finite
  dimension (example in `Basic.md`). Hence the universal property.
- Mathlib's star on `FreeAlgebra ℂ V` is complex-linear, not conjugate-linear, and `MonoidAlgebra` has no
  star. `FreeAlgebra.conjStar` (in `Mathematics/ForMathlib/FreeAlgebra/ConjStar.lean`) replaces it.
  `RingQuot.starRing` has no lemma for the star of a class, so the star on the quotient uses
  `RingQuot.lift`.
- `sum_lie`, `lie_sum`, `smul_lie`, `lie_smul` apply to operators on 𝓢(ℝⁿ) only with
  `LieRing.ofAssociativeRing` as a local instance, as in Physlib's `Commutation.lean`.
- Dominated convergence doesn't apply directly to ⟨φ, W_S(t x)ψ⟩, because ψ(r + tp) need not converge
  pointwise for ψ only in L². Split W_S(t(q, p)) into phase · shift · plane wave instead. For Schwartz
  functions it does apply, with the bound |g(r)| · sup|f|.
- W(t x) passes inside a time integral by `ContinuousLinearMap.intervalIntegral_comp_comm`, inner products
  do so with `innerSL ℂ ψ`, and the fundamental theorem of calculus is
  `Continuous.integral_hasStrictDerivAt`.
- `schwartzEquiv_inner` is stated with the inner product of the Schwartz submodule. Rewrite with
  `← Submodule.coe_inner` first to use it for states in L²(ℝⁿ).
- `hasDerivAt_integral_of_dominated_loc_of_deriv_le` needs `F`, `F'` and `x₀` given explicitly here, or
  unification picks the Schwartz function as the parameter.
- Mathlib has no injectivity of the Fourier transform on L¹. It is now in
  `Mathematics/ForMathlib/FourierInjective.lean`, proved by moving 𝓕 onto Schwartz functions.
- With `import PhyslibFrontier` and `open scoped FourierTransform`, `𝓕 f` for f on `Space n` becomes Physlib's
  transform to `WaveVectorSpace n`, not Mathlib's. Importing only the needed modules gives Mathlib's.
- On operators on `FermionicFockSpace`, `rw [zero_smul]` and `simp` fail for complex multiples of 1, although
  `exact zero_smul ℂ _` works. So {γ_i, γ_j} is stated as `if i = j then 2 else 0` in the operator ring, and
  multiples of 1 are only used in a general C*-algebra.
- *-homomorphisms of C*-algebras are continuous by an instance that needs `open scoped CStarAlgebra`.
- A real inner product space that is not complete may have no orthonormal basis, so
  `exists_fockSpaceMajoranaRepresentation` uses a basis of its completion.
- `CARSystem.fockSpaceMajoranaRepresentation` is reducible if there is at least one mode, so don't try to
  prove it irreducible. The name `fockRepresentation` is kept free for the irreducible one. It uses only
  γ_i = a_i† + a_i, and i(a_j† − a_j)(−1)^N commutes with every γ_i.

## Next steps, roughly in order of difficulty

1. Part 3: existence through the regular representation on ℓ²(V), in the style of
   `FermionicFockSpace.majoranaOperator` (a phase times a permutation of the basis),
   uniqueness through [1], Section 4.2.
2. Part 7, for example by von Neumann's proof with the projection P = (2π)^{−n} ∫ e^{−|x|²/4} W(x) dx.
   `isIrreducible_iff_inner_apply_eq_zero` should help: it shows that ψ ≠ 0 generates ℋ, and that P ≠ 0
   has rank one.
3. Optional, beyond the challenge: the Fock representation, which is irreducible. It needs creation and
   annihilation operators on `FermionicFockSpace`, the second fields i(a_i† − a_i), and labels in the complex one-particle
   space (two real labels per mode).
