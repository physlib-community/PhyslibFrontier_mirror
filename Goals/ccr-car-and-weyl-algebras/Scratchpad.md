# Scratchpad: CCR, CAR and Weyl algebras

## State of the challenge

| Part | State | Where |
| --- | --- | --- |
| 1 `PolynomialCCRAlgebraExists` | proved | `PolynomialCCRAlgebra.existsUnique_lift` |
| 2 `CARAlgebraExists` | open | `PolynomialCARAlgebra.existsUnique_lift` before completion |
| 3 `WeylAlgebraExistsUnique` | open | only `WeylSystem.IsCCRAlgebra` exists |
| 4 `SchrodingerCCR` | proved | `Operators/SchrodingerRepresentationField.lean` |
| 5 `SchrodingerWeyl` | proved | `WeylSystem/SchrodingerRepresentation.lean` |
| 6 `StoneTheorem` | proved | `WeylSystem.isSelfAdjoint_generator` |
| 7 `StoneVonNeumann` | open | |

Terms for `Solution.lean`, each checked against its part; write the file once every part is proved:
- part 1: the term given in `Evidence/Basic.md`;
- part 4: `⟨fun _ r s x y => schrodingerRepresentationFieldCLM_smul_add_smul r s x y,
  fun _ x => schrodingerRepresentationFieldOperator_isSymmetric x,
  fun _ x y => schrodingerRepresentationFieldCLM_commutation x y⟩`;
- part 5:
  `fun n => ⟨WeylSystem.schrodingerRepresentation n, fun x => WeylSystem.schrodingerRepresentation_apply x,
  WeylSystem.schrodingerRepresentation_isRegular n, WeylSystem.schrodingerRepresentation_isIrreducible n,
  fun x => WeylSystem.generator_schrodingerRepresentation x⟩`;
- part 6: `fun _ _ _ _ hω _ _ _ _ W hW x => W.isSelfAdjoint_generator x hω hW`.

## Latest change

Part 5, irreducibility of W_S, which completes part 5. New for any Weyl system:
`WeylSystem.isIrreducible_iff_inner_apply_eq_zero`, irreducibility as a condition on ⟨φ, W(x)ψ⟩. New for
W_S: the matrix elements in `Operators/WeylOperator/MatrixElements.lean`.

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

## Next steps, roughly in order of difficulty

1. Part 2, the C*-algebra. `PolynomialCARAlgebra` quotients by agreement under evaluation. Use `ext` and
   `liftAlgHom_star` to prove identities without choosing representatives. Descend N via `mk_eq_mk_iff`,
   complete, and extend `lift` by contractivity.
2. Part 2, a nonzero representation: the Fock representation, starting from Mathlib's `CliffordAlgebra`.
   Nontriviality of the algebra also needs it.
3. Part 3: existence through the regular representation on ℓ²(V), uniqueness through [1], Section 4.2.
4. Part 7, for example by von Neumann's proof with the projection P = (2π)^{−n} ∫ e^{−|x|²/4} W(x) dx.
   `isIrreducible_iff_inner_apply_eq_zero` should help: it shows that ψ ≠ 0 generates ℋ, and that P ≠ 0
   has rank one.
