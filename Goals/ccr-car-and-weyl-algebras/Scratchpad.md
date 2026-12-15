# Scratchpad: CCR, CAR and Weyl algebras

## State of the challenge

| Part | State | Where |
| --- | --- | --- |
| 1 `PolynomialCCRAlgebraExists` | proved | `PolynomialCCRAlgebra.existsUnique_lift` |
| 2 `CARAlgebraExists` | open | only `CARSystem` exists |
| 3 `WeylAlgebraExistsUnique` | open | only `WeylSystem.IsCCRAlgebra` exists |
| 4 `SchrodingerCCR` | proved | `Operators/SchrodingerRepresentationField.lean` |
| 5 `SchrodingerWeyl` | Weyl relations and regularity proved; irreducibility and generator = A̅_S open | `WeylSystem/SchrodingerRepresentation.lean` |
| 6 `StoneTheorem` | proved (latest change) | `WeylSystem.isSelfAdjoint_generator` |
| 7 `StoneVonNeumann` | open | |

Terms for `Solution.lean`, each checked against its part; write the file once every part is proved:
- part 1: the term given in `Evidence/Basic.md`;
- part 4: `⟨fun _ r s x y => schrodingerRepresentationFieldCLM_smul_add_smul r s x y,
  fun _ x => schrodingerRepresentationFieldOperator_isSymmetric x,
  fun _ x y => schrodingerRepresentationFieldCLM_commutation x y⟩`;
- part 5: the witness is `WeylSystem.schrodingerRepresentation n`, the first clause is
  `fun x => schrodingerRepresentation_apply x`, the second is
  `WeylSystem.schrodingerRepresentation_isRegular n`;
- part 6: `fun _ _ _ _ hω _ _ _ _ W hW x => W.isSelfAdjoint_generator x hω hW`.

## Latest change

Finished Stone's theorem in section F of `WeylSystem/Generator.lean`, and added uniqueness
(`eq_generator_of_isSelfAdjoint_of_le`). The missing inclusion Φ(x)† ⊆ Φ(x) came from pairing χ in the
domain of Φ(x)† with Φ(x) ∫₀^{−τ} W(s x)ψ ds for *every* ψ. No density argument, derivative of matrix
elements or deficiency index is needed. Facts about time integrals that don't mention the generator are
in section C of `WeylSystem/IsRegular.lean`. Also moved the status notes from `Basic.md` to this file.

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
  pointwise for ψ only in L². Split W_S(t(q, p)) into phase · shift · plane wave instead.
- W(t x) passes inside a time integral by `ContinuousLinearMap.intervalIntegral_comp_comm`, inner products
  do so with `innerSL ℂ ψ`, and the fundamental theorem of calculus is
  `Continuous.integral_hasStrictDerivAt`.

## Next steps, roughly in order of difficulty

1. Part 5, generator = A̅_S(x).
   - First show that Schwartz functions lie in the domain of the generator, with Φ(x) = A_S(x) there. This
     gives A_S(x) ⊆ Φ(x), and A̅_S(x) ⊆ Φ(x) since Φ(x) is self-adjoint, hence closed
     (`IsSelfAdjoint.isClosed`).
   - Then show A_S(x) is essentially self-adjoint: 𝓢(ℝⁿ) is dense and invariant under W_S(t x), hence a
     core for Φ(x) (Reed–Simon, Theorem VIII.10). If A̅_S(x) is shown self-adjoint another way,
     `eq_generator_of_isSelfAdjoint_of_le` finishes the proof.
2. Part 5, irreducibility of W_S.
3. Part 2: the CAR algebra and its Fock representation, starting from Mathlib's `CliffordAlgebra`.
4. Part 3: existence through the regular representation on ℓ²(V), uniqueness through [1], Section 4.2.
5. Part 7, for example by von Neumann's proof with the projection P = (2π)^{−n} ∫ e^{−|x|²/4} W(x) dx.
