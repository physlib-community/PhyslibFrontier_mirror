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
   `CCRSystem/PositionMomentum.lean`: `CCRSystem.position j = A(e_j, 0)` and
   `CCRSystem.momentum j = A(0, e_j)` for `Space.symplecticForm n`, with `[Q_i, P_j] = i δ_ij`,
   `A(q, p) = q·Q + p·P`, the converse `CCRSystem.ofPositionMomentum`, and
   `CCRSystem.adjoin_position_momentum_ccrSystem` (they generate the polynomial CCR algebra).
2. CAR. `CARSystem/` (`CARSystem`, `PolynomialCARAlgebra`, `CARAlgebra` with its universal
   property). Hilbert space representation: `CARSystem/FockSpaceMajoranaRepresentation.lean`.
   Uniqueness for finitely many Majorana modes: `CARSystem/MajoranaMonomial.lean` (products of the fields),
   `CARSystem/FiniteDimensional.lean` (they generate a finite-dimensional algebra),
   `CARSystem/ModeTwirl.lean` and `CARSystem/Faithful.lean` (`CARSystem.norm_lift_eq_norm_lift`:
   for labels of finite even dimension, a polynomial in the fields has the same norm in every
   realization).
   `CARSystem/GeneratedAlgebra.lean`: `generatedAlgebra` and `toGeneratedAlgebra`.
   `CARSystem/IsCARAlgebra.lean`: `IsCARAlgebra` and uniqueness for
   `Even (Module.finrank ℝ E)` (including infinite dimension). `IsCARAlgebra.isometry` gives
   faithfulness, `existsUnique_starAlgHom` the universal property and `existsUnique_starAlgEquiv`
   the unique field-preserving isomorphism for nonzero generated algebras. `CARAlgebra.isometry_lift`,
   `bijective_lift` and `range_lift` specialize this to the completion. Odd finite dimension is
   excluded because uniqueness fails there.
   `CARSystem.norm_map_lift` in `IsCARAlgebra.lean` reduces field polynomials to finite
   even-dimensional label spaces using `FreeAlgebra.exists_submodule_lift_of_finrank` in
   `Mathematics/ForMathlib/FreeAlgebra/Lift.lean`.
3. Weyl. `WeylSystem/Basic.lean`, `IsCCRAlgebra.lean` (generated C*-algebra, uniqueness up to
   *-isomorphism for a symplectic form), `WeylAlgebra/Basic.lean`, `IsRegular.lean`, `Generator.lean`
   (Stone's theorem: `isSelfAdjoint_generator`, uniqueness `eq_generator_of_isSelfAdjoint_of_le`),
   `IsIrreducible.lean`, `IsUnitarilyEquivalent.lean`.
4. Schrödinger representation. `Operators/SchrodingerRepresentationField.lean` (`A_S`),
   `Operators/WeylOperator/` (`W_S`), `WeylSystem/SchrodingerRepresentation/Basic.lean` (Weyl
   system, regular, irreducible, generator is the closure of `A_S(x)`, `stone_von_neumann`).
   `CCRRepresentation/SchrodingerRepresentation.lean`: `A_S` on the Schwartz functions as a
   `CCRRepresentation`, the closure of its field operators generates `W_S(t x)`, and they are
   essentially self-adjoint. In the same file, `Q_j` and `P_j` of the polynomial CCR algebra act as
   Physlib's `𝓧 volume j` (on the Schwartz functions) and `ℏ⁻¹ • 𝓟 j`.
   `Operators/SpaceD/PositionMomentumUncertainty.lean`: `heisenberg_uncertainty_position_momentum`,
   which is `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2` for normalised Schwartz states.
   From Weyl to CCR: `WeylSystem/SmoothVectors.lean` (`smoothVectors`, the states `ψ` with
   `x ↦ W(x) ψ` smooth; mapped into themselves by Weyl and field operators; dense for a regular
   Weyl system on a finite-dimensional phase space) and `CCRRepresentation/OfWeylSystem.lean`
   (`ofWeylSystem`, the generators on the smooth vectors as a `CCRRepresentation`; their closures
   are the generators `Φ(x)`, also in the Schrödinger representation).
   The smooth vectors are the largest common domain (`CCRRepresentation.domain_le_smoothVectors`):
   if the field operators of a `CCRRepresentation` are restrictions of the generators, its domain
   lies in the smooth vectors. So the Schwartz functions are smooth vectors of `W_S`
   (`WeylSystem/SchrodingerRepresentation/SmoothVectors.lean`), and there `ofWeylSystem` acts as
   `A_S(x)`.
   Displacement `Φ(x) W(y) ψ = W(y) (Φ(x) ψ - ω(x, y) ψ)`: `WeylSystem.apply_mem_graph_generator` on
   the domain of `Φ(x)`, `CCRRepresentation.ofWeylSystem_apply_weylSystem_apply` on the smooth
   vectors.
   `HarmonicOscillator/PolynomialHamiltonian.lean`: `polynomialHamiltonian` uses physical
   momentum `ℏP`. Its position and momentum commutators hold in the algebra and on any CCR
   domain. Its Schrödinger operator is the restriction of `hamiltonian` to Schwartz functions
   and has the oscillator eigenstates with their usual energies.

   `WeylSystem.Intertwining` in `WeylSystem/Intertwining.lean` and its application in `CCRRepresentation/OfWeylSystem.lean`: transport of generator graphs and domains, smooth vectors and
   CCR fields under unitary equivalence with linear coordinate changes. In
   `WeylSystem/SchrodingerRepresentation/SmoothVectors.lean`, `stone_von_neumann_generator`
   gives simultaneous equivalence to Schrödinger generators. `ofWeylSystem_apply_symm_apply_schwartzEquiv`
   gives the action on transported Schwartz functions.

   `WeylSystem/WeylAlgebra/`: `WeylAlgebra.lift`, its uniqueness, range and isometry,
   `symplecticEquiv` for coordinate changes, and criteria for invariant subspaces
   (`IsIrreducible.lean`) and unitary intertwining (`IsUnitarilyEquivalent.lean`).
   `WeylSystem/WeylAlgebra/SchrodingerRepresentation.lean`: `WeylAlgebra.schrodingerRepresentation`
   and `WeylAlgebra.stone_von_neumann` on all algebra elements.

   `CCRSystem/SymplecticEquiv.lean` and `CCRRepresentation/PolynomialIntertwining.lean`:
   symplectic relabeling and unitary transport for all polynomial CCR operators.
   `WeylSystem/SchrodingerRepresentation/SmoothVectors.lean`: `stone_von_neumann_polynomialOperator`
   on smooth vectors and graph inclusion from the Schwartz domain.

   CAR representation transport: `CARSystem/CARAlgebra/OrthogonalEquiv.lean` lifts orthogonal
   label changes to algebra isomorphisms, characterizes unitary implementation on Hilbert
   spaces and computes fermion parity, line and hyperplane reflections and their products.

   `WeylSystem/SchrodingerRepresentation/PositionMoments.lean`: full position generators,
   smooth-vector invariance under polynomial position weights, absolute integrability,
   finite radial moments and smooth Fourier integrals with bounded derivatives.

   `WeylSystem/SchrodingerRepresentation/Fourier.lean`: Fourier covariance by density from
   smooth vectors, Fourier invariance of that domain, frequency moments, smooth representatives,
   bounded derivatives of radial polynomial weights times the wavefunction and rapid decay at
   order zero. Uses `MeasureTheory.Lp.fourier_ae_eq` in `ForMathlib/Analysis/Fourier/LpSpace.lean`.

   `WeylSystem/SchrodingerRepresentation/SchwartzSubmodule.lean`: smooth vectors equal
   the Schwartz submodule, `ofWeylSystem_schrodingerRepresentation` identifies the CCR
   representations, and `stone_von_neumann_schwartzSubmodule` transports polynomial graphs
   on exactly that domain. Uses the weighted derivative criterion in
   `Mathematics/ForMathlib/Analysis/Distribution/SchwartzSpace.lean`.

   `CCRSystem/Faithful.lean`: `PolynomialCCRAlgebra.injective_algHom` by ordering one canonical
   coordinate at a time and differentiating by commutators. `CCRRepresentation/PolynomialRepresentation.lean`
   gives faithfulness on nonzero Hilbert spaces for standard phase space, specialized to Schwartz
   functions in `CCRRepresentation/SchrodingerRepresentation.lean`.

   `Operators/UnitaryExponential.lean` defines the exponential by the evolution equation and
   proves uniqueness. `WeylSystem.stone` and `apply_smul_eq_unitaryExponential` in `Generator.lean`
   give the exponential form for regular Weyl systems, specialized to the closed Schrödinger
   field in `SchrodingerRepresentation/Basic.lean`. This completes the direction.

   Both modules describe the one-parameter group of Weyl displacements along a fixed vector.

   `UnitaryExponential.lean` links Stone’s original announcement on p. 173 alongside Hall.

## Notes

- `hasFDerivAt_of_hasLineDerivAt` (`ForMathlib/Analysis/Calculus/LineDeriv.lean`) gets a Fréchet
  derivative from continuous directional derivatives. With `WeylSystem.hasLineDerivAt_apply` it is
  the way to differentiate `z ↦ W(z) ψ` when only the generators on `ψ` are known.
- `open scoped ContDiff` turns `ω` into a reserved token and breaks files that call the form `ω`.
  Use a local notation for `∞`, as in `WeylSystem/SmoothVectors.lean`.
- For operators `S ≤ T`, `LinearPMap.standardDeviation_eq_of_le` moves an uncertainty relation from
  the operators on a common domain to operators with larger domains.
- `CCRSystem.momentum` has `ℏ = 1`. Physlib's `𝐩 j` and `𝓟 j` are `ℏ` times it, the field operator
  of `(0, ℏ e_j)`.
- For an identity in a noncommutative *-algebra that is linear in the commutators, expand with
  `simp only [add_mul, mul_add, smul_mul_smul_comm]` and use
  `linear_combination (norm := module)`. The default `ring1` needs a commutative ring.
- A real scalar `r` acts on `Module.End ℂ domain` through the real structure of the domain. To
  compare with `(r : ℂ) • _`, apply to a state and use `Complex.coe_smul` (see
  `CCRRepresentation.apply_smul_add_smul`).
- To prove a property of every element of `PolynomialCCRAlgebra ω`, use
  `induction p using PolynomialCCRAlgebra.induction`. Two algebra homomorphisms out of it are
  compared with `PolynomialCCRAlgebra.algHom_ext`.
- `Module.End ℂ 𝓢(Space n, ℂ)` is moved to the Schwartz submodule of `L²` with
  `(schwartzEquiv volume).conjAlgEquiv ℂ`, which keeps products, so commutators transfer directly.
