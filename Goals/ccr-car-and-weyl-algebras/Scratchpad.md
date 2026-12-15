# Scratchpad: CCR, CAR and Weyl algebras

## State of the challenge

| Part | State | Where |
| --- | --- | --- |
| 1 `PolynomialCCRAlgebraExists` | proved | `PolynomialCCRAlgebra.existsUnique_lift` |
| 2 `CARAlgebraExists` | open | only `CARSystem` exists |
| 3 `WeylAlgebraExistsUnique` | open | only `WeylSystem.IsCCRAlgebra` exists |
| 4 `SchrodingerCCR` | proved | `Operators/SchrodingerRepresentationField.lean` |
| 5 `SchrodingerWeyl` | all proved except irreducibility | `WeylSystem/SchrodingerRepresentation.lean` |
| 6 `StoneTheorem` | proved | `WeylSystem.isSelfAdjoint_generator` |
| 7 `StoneVonNeumann` | open | |

Terms for `Solution.lean`, each checked against its part; write the file once every part is proved:
- part 1: the term given in `Evidence/Basic.md`;
- part 4: `⟨fun _ r s x y => schrodingerRepresentationFieldCLM_smul_add_smul r s x y,
  fun _ x => schrodingerRepresentationFieldOperator_isSymmetric x,
  fun _ x y => schrodingerRepresentationFieldCLM_commutation x y⟩`;
- part 5, given `h : ∀ n, (WeylSystem.schrodingerRepresentation n).IsIrreducible`:
  `fun n => ⟨WeylSystem.schrodingerRepresentation n, fun x => WeylSystem.schrodingerRepresentation_apply x,
  WeylSystem.schrodingerRepresentation_isRegular n, h n,
  fun x => WeylSystem.generator_schrodingerRepresentation x⟩`;
- part 6: `fun _ _ _ _ hω _ _ _ _ W hW x => W.isSelfAdjoint_generator x hω hW`.

## Latest change

Proved the generator clause of part 5, generator = A̅_S(x). One criterion, section G of
`WeylSystem/Generator.lean`, gives both inclusions: Φ(x)ψ = χ follows from
d/dt ⟨φ, W(t x)ψ⟩ = i⟨φ, W(t x)χ⟩ for a dense set of φ. Used with φ, ψ Schwartz it gives A_S(x) ⊆ Φ(x). Used
with χ in the domain of A_S(x)† it gives A_S(x)† ⊆ Φ(x). So no L² limit of difference quotients and no
deficiency index is needed. The new file `Operators/WeylOperator/Schwartz.lean` has W_S(x) as a map 𝓢 → 𝓢;
the old `Operators/WeylOperator.lean` is now `Operators/WeylOperator/Basic.lean`. Essential self-adjointness
of A_S(x) follows in two lines from `generator_schrodingerRepresentation` and `isSelfAdjoint_generator`; if
it is needed as a lemma, it belongs under the field operator, not under `WeylSystem`.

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

## Next steps, roughly in order of difficulty

1. Part 5, irreducibility of W_S. Let K be a closed invariant subspace, ψ ∈ K and φ ∈ K^⊥. Then
   ⟨φ, W_S(q, p)ψ⟩ = 0 for all q, p. For fixed p this is, up to a phase, the Fourier transform in q of
   φ(r)* ψ(r + p), which is integrable. So φ(r)* ψ(r + p) = 0 for almost every r, for each p. Integrating
   |φ(r)|² |ψ(r + p)|² over p and r gives ‖φ‖² ‖ψ‖² = 0. Not started; Mathlib's injectivity of the Fourier
   transform on L¹ functions or finite measures should be the main input. `IsIrreducible` also needs L²(ℝⁿ)
   to be nonzero.
2. Part 2: the CAR algebra and its Fock representation, starting from Mathlib's `CliffordAlgebra`.
3. Part 3: existence through the regular representation on ℓ²(V), uniqueness through [1], Section 4.2.
4. Part 7, for example by von Neumann's proof with the projection P = (2π)^{−n} ∫ e^{−|x|²/4} W(x) dx.
