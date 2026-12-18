# Scratchpad: CCR, CAR and Weyl algebras

## State of the challenge

All seven parts are proved, and `Evidence/Solution.lean` proves `challenge`.

| Part | Where |
| --- | --- |
| 1 `PolynomialCCRAlgebraExists` | `PolynomialCCRAlgebra.existsUnique_lift` |
| 2 `CARAlgebraExists` | `CARAlgebra.existsUnique_lift`, `CARSystem.exists_fockSpaceMajoranaRepresentation` |
| 3 `WeylAlgebraExistsUnique` | `WeylSystem/WeylAlgebra.lean`, `WeylSystem.IsCCRAlgebra.exists_starAlgEquiv` |
| 4 `SchrodingerCCR` | `Operators/SchrodingerRepresentationField.lean` |
| 5 `SchrodingerWeyl` | `WeylSystem/SchrodingerRepresentation.lean` |
| 6 `StoneTheorem` | `WeylSystem.isSelfAdjoint_generator` |
| 7 `StoneVonNeumann` | `WeylSystem.stone_von_neumann` |

`Solution.lean` repeats the definitions of `Challenge.lean` word for word, because CI compiles each file in `Questions/` on
its own, so one cannot import the other. If `Challenge.lean` changes, copy the change.

## Notes on the parts

Part 7:
- `Mathematics/ForMathlib/SymplecticBasis.lean`: a symplectic basis of any finite-dimensional symplectic space. Mathlib
  has none. The induction step is two lemmas on the vectors orthogonal to a pair `e`, `f` with ω(e, f) = 1.
  `Space.exists_linearEquiv_symplecticForm_eq` turns the basis into canonical coordinates;
- `WeylSystem/VacuumProjection.lean`: von Neumann's P = (2π)^{−n} ∫ e^{−|x|²/4} W(x) dx, with P W(z) P = e^{−|z|²/4} P
  and P ≠ 0, and the vacuum state. The phase space is an inner product space with ω(x, y) = ⟨x, Jy⟩, because Mathlib's
  Gaussian and Fourier integrals need one. `Space n × Space n` has the sup norm, so
  `exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm` moves to `WithLp 2 (Space n × Space n)`;
- `WeylSystem/IsUnitarilyEquivalent.lean`: irreducible systems with equal expectation values in one state are equivalent,
  and any two regular irreducible systems of ℝ²ⁿ are equivalent (`IsIrreducible.isUnitarilyEquivalent`). So the
  Gaussian wavefunction in L²(ℝⁿ) is never needed: W_S has a vacuum by the general lemma. That P has rank one is not
  needed either. The equality of the norms of ∑ c_x W(x)Ω and ∑ c_x W′(x)Ω′, `norm_linearCombination_apply_eq`, is in
  `WeylSystem/Basic.lean`, because its statement does not mention unitary equivalence;
- `WeylSystem/SchrodingerRepresentation.lean`: the theorem, `stone_von_neumann`. A separate file named after the theorem
  was sent back in review, because files are named after definitions.

Parts 1 to 6:
- uniqueness in part 3 rests on ∑ |c_x|² ≤ ‖∑ c_x W(x)‖² (`NormLinearCombination.lean`), not on a maximal C*-norm or
  simplicity;
- "regular" in `TwistedRegularRepresentation.lean` is that of group representations, not `WeylSystem.IsRegular`, which
  fails there.

`CARAlgebra` (part 2) uses `Mathematics/ForMathlib/CStarAlgebra/Completion.lean`. Part 3 did not need it.

## Latest change

A `clean-up` of `Evidence/Basic.md`, which is now evidence only. It no longer quotes the proof term of each part
(that is `Solution.lean`'s job; Basic.md names the declarations `solution` uses), no longer explains why `Solution.lean`
repeats `Challenge.lean` (see above), and no longer marks lemmas as "proved" or "proved earlier". Its remark that the
operators on 𝒟 would first have to be put in a *-algebra is Next step 3 below.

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
- To compare two Weyl systems, use `WeylSystem.prod` (pairs in 𝒜 × ℬ) and the C*-algebra it generates. Its
  projections are isometric, so a *-homomorphism 𝒜 → ℬ comes from inverting one of them, without extending maps by
  continuity.
- The number of W(x) in (∑ c_x W(x))ⁿ is bounded inside `exists_pow_eq_linearCombination`, without a separate
  definition for the vectors ∑ m_x x. A general definition of this kind was sent back in review.
- In the Gaussian integral for P W(z) P, use the symmetric variables x − u/2 and x + u/2. Then the x-integral is a
  Gaussian times a plane wave with a real wavevector, which is the only case Mathlib's
  `GaussianFourier.integral_cexp_neg_mul_sq_norm_add` covers.
- The integrability of e^{−‖x‖²/4} is a local `have` in both lemmas of `VacuumProjection.lean` that use it. As a
  separate lemma, even a private one, it was sent back in review as mathematics in a physics file.
- `congr 1` on products of complex exponentials with the (2π)^{d/2} constant times out. Use `refine congrArg ...`.
- Run `lake build` before `lake env lean`. The build cache can be older or newer than the source, for example with
  lemmas of an earlier change that was not merged, and `lake env lean` then checks against those.
- `docs/references.bib` can't be changed by a `goal` change. [1] (Bär, Ginoux, Pfäffle) has no entry there, so
  the Lean files cite Dereziński and Hall, and only `Basic.md` cites [1].

## Next steps

The challenge is proved. What remains is optional and goes beyond it:
1. The operator exponential e^{itΦ} of an unbounded self-adjoint operator. With it, parts 5 and 6 could be stated
   literally instead of through the generator. Physlib has no functional calculus for this yet.
2. The Fock representation of the CAR, which is irreducible. It needs creation and annihilation operators on
   `FermionicFockSpace`, the second fields i(a_i† − a_i), and labels in the complex one-particle space (two real labels
   per mode).
3. The operators on 𝓢(ℝⁿ) as a *-algebra, so that A_S becomes a *-homomorphism out of `PolynomialCCRAlgebra`.
