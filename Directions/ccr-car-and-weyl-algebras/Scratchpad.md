# CCR, CAR and Weyl algebras: scratchpad

Conventions: `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`, `[A(x), A(y)] = iω(x, y) 1`,
`{B(x), B(y)} = 2 g(x, y) 1`, units `ℏ = 1`. The form is called `ω` in Lean (`Π` is reserved).
Phase space `ℝ²ⁿ` is `Space n × Space n` with `Space.symplecticForm n`. All files are under
`PhyslibFrontier/QuantumMechanics/`.

## Done, by section of the direction

1. CCR. `CCRSystem/Basic.lean` (`CCRSystem`: the relations in a *-algebra),
   `CCRSystem/PolynomialCCRAlgebra.lean` (the polynomial CCR algebra and its universal property).
   Hilbert space representation: `CCRRepresentation/Basic.lean`. `CCRRepresentation ω H` is a
   dense common domain `domain : Submodule ℂ H`, a real-linear `V →ₗ[ℝ] Module.End ℂ domain`,
   symmetry and the CCR on the domain. Equality is proved with `CCRRepresentation.ext`. It
   is a separate structure and not a `CCRSystem`, because `Module.End ℂ domain` has no adjoint.
   Lemmas: `commutation_relation_apply`, `fieldOperator`
   (`A(x)` as a `LinearPMap`, symmetric, densely defined, closable),
   `rawCommutatorExpectation_fieldOperator`, and `heisenberg_uncertainty`, which uses Physlib's
   `LinearPMap.state_uncertainty_of_raw_commutator`.
   `CCRRepresentation/PolynomialRepresentation.lean`: the polynomial CCR algebra on the common
   domain, `polynomialRepresentation : PolynomialCCRAlgebra ω →ₐ[ℂ] Module.End ℂ A.domain`, its
   uniqueness, `⟨π(p) u, v⟩ = ⟨u, π(p*) v⟩`, `⟨u, π(p* p) u⟩ = ‖π(p) u‖²`, the converse
   `ofPolynomialRepresentation` with both round trips, and `polynomialOperator` (`π(p)` as a
   closable `LinearPMap`, symmetric for `p* = p`). It uses `PolynomialCCRAlgebra.liftLinearMap`,
   which lifts a real-linear map with the CCR into any complex algebra, without an adjoint.
2. CAR. `CARSystem/` (`CARSystem`, `PolynomialCARAlgebra`, `CARAlgebra` with its universal
   property). Hilbert space representation: `CARSystem/FockSpaceMajoranaRepresentation.lean`.
3. Weyl. `WeylSystem/Basic.lean`, `IsCCRAlgebra.lean` (generated C*-algebra, uniqueness up to
   *-isomorphism for a symplectic form), `WeylAlgebra.lean`, `IsRegular.lean`, `Generator.lean`
   (Stone's theorem: `isSelfAdjoint_generator`, uniqueness `eq_generator_of_isSelfAdjoint_of_le`),
   `IsIrreducible.lean`, `IsUnitarilyEquivalent.lean`.
4. Schrödinger representation. `Operators/SchrodingerRepresentationField.lean` (`A_S`),
   `Operators/WeylOperator/` (`W_S`), `WeylSystem/SchrodingerRepresentation.lean` (Weyl system,
   regular, irreducible, generator is the closure of `A_S(x)`, `stone_von_neumann`).
   `CCRRepresentation/SchrodingerRepresentation.lean`: `A_S` on the Schwartz functions as a
   `CCRRepresentation`, the closure of its field operators generates `W_S(t x)`, and they are
   essentially self-adjoint.
   From Weyl to CCR: `WeylSystem/SmoothVectors.lean` (`smoothVectors`, the states `ψ` with
   `x ↦ W(x) ψ` smooth; mapped into themselves by Weyl and field operators; dense for a regular
   Weyl system on a finite-dimensional phase space) and `CCRRepresentation/OfWeylSystem.lean`
   (`ofWeylSystem`, the generators on the smooth vectors as a `CCRRepresentation`; their closures
   are the generators `Φ(x)`, also in the Schrödinger representation).

## Next steps

1. Smooth vectors of the Schrödinger representation: the Schwartz functions are smooth vectors of
   `WeylSystem.schrodingerRepresentation`, and conversely, so `CCRRepresentation.ofWeylSystem` of it
   is `CCRRepresentation.schrodingerRepresentation`. So far only the closures of the field operators
   are known to agree. A related lemma for all Weyl systems is covariance: `W(y)` maps the domain of
   `Φ(x)` into itself, with `Φ(x) W(y) ψ = W(y) (Φ(x) ψ - ω(x, y) ψ)` (check the sign against
   `WeylSystem.apply_mul_apply_mul_apply_neg`).
2. Uniqueness of the CAR algebra, as `WeylSystem.IsCCRAlgebra.exists_starAlgEquiv` gives for Weyl:
   `CARAlgebra.lift B` preserves norms when the target is nonzero. Not started.
3. Concrete operators in the Schrödinger representation: the position–momentum form
   `σ(Q_j) σ(P_j) ≥ 1/2` of `CCRRepresentation.heisenberg_uncertainty`, and the operator of an
   explicit polynomial, for example `Q_j² + P_j²`, from `polynomialRepresentation`.

## Notes

- `open scoped ContDiff` turns `ω` into a reserved token and breaks files that call the form `ω`.
  Use a local notation for `∞`, as in `WeylSystem/SmoothVectors.lean`.
- `W(t x) = e^{itΦ(x)}` is expressed as "`Φ(x)` is the generator of `t ↦ W(t x)`". The exponential
  of an unbounded self-adjoint operator is not available in Mathlib or Physlib.
- A real scalar `r` acts on `Module.End ℂ domain` through the real structure of the domain. To
  compare with `(r : ℂ) • _`, apply to a state and use `Complex.coe_smul` (see
  `CCRRepresentation.apply_smul_add_smul`).
- To prove a property of every element of `PolynomialCCRAlgebra ω`, use
  `induction p using PolynomialCCRAlgebra.induction`. Two algebra homomorphisms out of it are
  compared with `PolynomialCCRAlgebra.algHom_ext`.
- `Module.End ℂ 𝓢(Space n, ℂ)` is moved to the Schwartz submodule of `L²` with
  `(schwartzEquiv volume).conjAlgEquiv ℂ`, which keeps products, so commutators transfer directly.
