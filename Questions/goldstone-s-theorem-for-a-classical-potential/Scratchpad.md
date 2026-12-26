# Scratchpad: Goldstone's theorem for a classical potential

## Plan

The field space `E` is a finite-dimensional real inner product space (the kinetic term
`½‖∂φ‖²` fixes the inner product, which the eigenvalues of the mass matrix need). The mass matrix
is `massMatrix V φ₀ = fderiv ℝ (gradient V) φ₀`, so `⟪M ψ, χ⟫ = ∂²V(φ₀)(ψ, χ)`.

1. **Done** (first change): the infinitesimal Goldstone theorem, for linear generators:
   - `PhyslibFrontier/ClassicalMechanics/MassMatrix/Basic.lean`: `massMatrix`, its matrix
     elements (second derivatives), and that it is symmetric for a `C²` potential.
   - `PhyslibFrontier/ClassicalMechanics/InfinitesimalSymmetry/Basic.lean`:
     `IsInfinitesimalSymmetry V T` (`∂V(φ)(Tφ) = 0` for all `φ`), and the differentiated identity
     `∂²V(φ₀)(ψ, Tφ₀) + ∂V(φ₀)(Tψ) = 0`.
   - `.../ClassicalMechanics/UnbrokenGenerators/Basic.lean`: `unbrokenGenerators ρ φ₀`
     (`ρ X φ₀ = 0`) for generators `ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E`.
   - `.../ClassicalMechanics/GoldstoneModes/Basic.lean`: `goldstoneModes ρ φ₀` (the `ρ X φ₀`)
     and `dim (goldstoneModes) + dim 𝔥 = dim 𝔤`.
   - `.../InfinitesimalSymmetry/GoldstoneTheorem.lean`: Goldstone's theorem
     `IsInfinitesimalSymmetry.goldstone_theorem` (`M (T φ₀) = 0` at a critical point; and
     `goldstone_theorem_of_isLocalMin`).
   - `.../ClassicalMechanics/GoldstoneModes/Massless.lean`: `goldstoneModes ≤ ker M` and
     `dim (goldstoneModes) ≤ dim ker M` (`finrank_goldstoneModes_le_finrank_ker_massMatrix`).
   (Review asked for one key definition per file, each key definition in its own folder,
   Goldstone's theorem named `goldstone_theorem`, and every lemma under a definition its statement
   mentions.)
2. **Done** (second change): Lie groups as sources of infinitesimal symmetries.
   - `InfinitesimalSymmetry/Basic.lean`: `isInfinitesimalSymmetry_iff_forall_exp`, `T` is an
     infinitesimal symmetry iff `V (exp(tT) φ) = V φ` for all `t`, `φ`.
   - `SymmetryGenerator/Basic.lean`: `symmetryGenerator I ρ`, the derivative at `1` of
     `ρ : G →* E →L[ℝ] E`, as a linear map from `GroupLieAlgebra I G`; its value as the velocity
     of `ρ (γ t)` along a curve (`hasDerivAt_symmetryGenerator`) and of `g ↦ ρ g φ`; and
     `isInfinitesimalSymmetry_symmetryGenerator` when `V (ρ g φ) = V φ`.
   - `SymmetryGenerator/GoldstoneTheorem.lean`: `symmetryGenerator_goldstone_theorem` and
     `dim G − dim 𝔥 ≤ dim ker M`
     (`finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix`).
   Only `MDifferentiableAt … ρ 1` is assumed, not `LieGroup`. `finrank (GroupLieAlgebra I G)` is
   `finrank` of the model space `F` by `rfl`.
3. **Done** (fourth change): the stabiliser, called the unbroken subgroup.
   - `Mathematics/ForMathlib/Geometry/Manifold/IntegralCurve.lean`: integral curves of a `C¹` vector
     field are `C¹` (`IsMIntegralCurveAt.contMDiffAt`; Mathlib only gives differentiability).
     Beside it, `GroupLieAlgebra.lean`: `mulInvariantVectorField_apply_one`; and
     `SmoothEmbedding.lean`: a `C^n` map with values in the range of a smooth embedding lifts
     (`exists_contMDiffAt_comp_eventuallyEq`), and the velocity of a curve in the range lies in the
     range of the derivative (`exists_mfderiv_eq_of_hasMFDerivAt`).
   - `SymmetryGenerator/Basic.lean`: `hasDerivAt_mul_symmetryGenerator`,
     `d/dt ρ(γ t) = ρ(γ t) T` along an integral curve of the left-invariant field of `X`.
   - `UnbrokenSubgroup/Basic.lean`: `unbrokenSubgroup ρ φ₀ : Subgroup G`, defined as Mathlib's
     `MulAction.stabilizer` for the action through `ρ`, and that it is closed.
   - `UnbrokenSubgroup/LieAlgebra.lean`: `X` is unbroken iff it is the velocity of a `C¹` curve in
     `H` (the integral curve of its left-invariant field,
     `eventually_mem_unbrokenSubgroup_of_isMIntegralCurveAt`); and, when `H` has a
     `ChartedSpace` structure with
     `IsSmoothEmbedding J I 1 (Subtype.val : unbrokenSubgroup ρ φ₀ → G)`, `T₁H = 𝔥` and
     `dim 𝔥 = dim H` (`finrank_unbrokenGenerators_symmetryGenerator`).
   - `UnbrokenSubgroup/GoldstoneTheorem.lean`: `dim G − dim H ≤` number of zero eigenvalues
     (`finrank_sub_finrank_le_card_eigenvalues_massMatrix_eq_zero`).
4. **Done** (fourth change): `card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker` in
   `MassMatrix/Basic.lean`, the number of zero eigenvalues of `M` with multiplicity is
   `finrank (ker M)`.
5. **Done** (third change): the O(N) example, in `ClassicalMechanics/LinearSigmaModel/`.
   - `Basic.lean`: the structure `LinearSigmaModel N` (`coupling` `λ > 0`,
     `vacuumExpectationValue` `v > 0`), `potential` on `EuclideanSpace ℝ (Fin N)`, its smoothness
     (`contDiff_potential`), O(N) invariance under `≃ₗᵢ[ℝ]`, minima (`isMinOn_potential_iff`, needs
     `NeZero N`) and gradient.
   - `MassMatrix.lean`: `massMatrix_potential_apply` at any `φ`; at a minimum the eigenspaces for `0`
     and `8λv²` are `(ℝ ∙ φ₀)ᗮ` and `ℝ ∙ φ₀`, of dimension `N - 1` and `1`.
   Optional extra: the antisymmetric `T` are infinitesimal symmetries of `potential`, and their
   Goldstone modes at a minimum are all of `(ℝ ∙ φ₀)ᗮ`, so Goldstone's bound is an equality here.
   Neither Mathlib nor Physlib gives `Matrix.orthogonalGroup` a `LieGroup` instance; the masses
   didn't need one.
6. **Done** (fifth change): the question stated and proved, and marked finished.
   - `InfinitesimalSymmetry/GoldstoneTheorem.lean` and `SymmetryGenerator/GoldstoneTheorem.lean`: the
     kernel of the Hessian on a normed space, with no inner product
     (`IsInfinitesimalSymmetry.fderiv_fderiv_apply_eq_zero` and
     `fderiv_fderiv_symmetryGenerator_apply_eq_zero`). `goldstone_theorem` now follows from the first.
   - `Evidence/Challenge.lean` and `Evidence/Solution.lean`: seven lemmas. They are the kernel of the
     Hessian, `𝔥` as the Lie algebra of `H`, the count with `dim 𝔥` (no assumption on `H`), the count
     with `dim H` for an embedded `H`, and the O(N) invariance and masses.

Nothing the question asks is left to do. Optional extras, beyond the question:
- the closed subgroup theorem for stabilisers, which would remove the `IsSmoothEmbedding` hypothesis
  of the fourth lemma;
- the Goldstone modes of O(N) described in step 5.

## Notes

- The gradient of a product such as `c φ • φ`: use `HasFDerivAt.fun_smul` with `hasFDerivAt_id`, then
  `simp only [id_eq] at h`. Compute a mass matrix with `massMatrix_eq_of_hasFDerivAt` rather than by
  unfolding `massMatrix` (review asks for this).
- In this Mathlib, `HasDerivAt`/`HasFDerivAt` unfold to `HasFDerivAtFilter`, so dot notation
  such as `h.clm_apply` or `h.comp_hasDerivAt` fails: write `HasFDerivAt.clm_apply h …`.
- `InnerProductSpace.toDual ℝ E` is conjugate-linear in type even over `ℝ`; `massMatrix/Basic`
  builds the real-linear `StrongDual ℝ E →L[ℝ] E` by hand inside a proof.
- `docs/references.bib` can't be edited by the question task. It has entries for Goldstone 1961,
  Goldstone–Salam–Weinberg 1962, Burgess's review and Peskin & Schroeder. `landau_mechanics` is
  only a comment in the bib file, not an entry, so CI rejects it.
- The Goldstone argument only needs a critical point (`fderiv ℝ V φ₀ = 0`); a minimum gives it
  by `IsLocalMin.fderiv_eq_zero`.
- `simp` doesn't see through the tangent spaces of `E →L[ℝ] E` (it looks for `ContinuousSMul` and
  fails). Give the composed derivative as a term and close the goal with `exact`, as in
  `hasDerivAt_symmetryGenerator`.
- `HasMFDerivAt.congr_of_eventuallyEq` puts a `tangentSpaceCast` in the derivative. It unfolds, so
  `exact` closes the goal once the base points agree (as in `exists_mfderiv_eq_of_hasMFDerivAt`,
  where `obtain ⟨δ, rfl, …⟩` makes them agree).
- To lift a curve in `G` that lies in `H` to a curve in the manifold `H`, use
  `IsSmoothEmbedding.exists_contMDiffAt_comp_eventuallyEq`. It needs the curve to be `C¹`, not only
  differentiable.
- In the question's files, put `[LieGroup …]` and `[FiniteDimensional ℝ F]` in each lemma rather than
  in a `variable`, or `Solution.lean` warns about unused section variables.
- Mathlib has no `IsSmoothEmbedding.of_le`, so the challenge asks for a `C¹` embedding directly.
