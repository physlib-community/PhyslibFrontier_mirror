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
3. **To do**: the stabiliser. Show `X ∈ unbrokenGenerators (symmetryGenerator I ρ) φ₀` iff `X` is
   tangent at `1` to `H = {g | ρ g φ₀ = φ₀}`: there is `γ : ℝ → G` with `γ 0 = 1`,
   `HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (toSpanSingleton ℝ X)`, and `ρ (γ t) φ₀ = φ₀` for `t` near `0`.
   - `←`: `hasDerivAt_symmetryGenerator`, `HasDerivAt.clm_apply`, uniqueness against a constant
     (tried, short).
   - `→` (not tried to the end): no group exponential is needed. Take a local integral curve of
     `mulInvariantVectorField X` through `1`
     (`exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless` with
     `contMDiff_mulInvariantVectorField`; needs `LieGroup I (minSmoothness ℝ 3) G`,
     `CompleteSpace F`, `BoundarylessManifold I G`, and `ρ` differentiable everywhere). Along it
     `d/dt ρ(γ t) φ₀ = ρ(γ t) (symmetryGenerator I ρ X φ₀) = 0`.
   This could then give `dim 𝔥 = dim H` when `H` has a compatible Lie group structure.
4. **To do**: the number of zero eigenvalues of the symmetric `M`, counted with multiplicity
   (`LinearMap.IsSymmetric.eigenvalues`), equals `finrank (ker M)`.
5. **To do**: O(N) example, `E = EuclideanSpace ℝ (Fin N)`, `V φ = λ (‖φ‖² − v²)²` with `λ > 0`:
   minima are `‖φ₀‖ = v`; `∂²V(φ₀)(ψ, χ) = 8λ⟪φ₀, ψ⟫⟪φ₀, χ⟫`, so `M = 8λ φ₀ φ₀ᵀ`:
   eigenvalue `8λv²` on `φ₀`, `0` on `φ₀⊥` (`N − 1` modes). The O(N) generators are the
   antisymmetric matrices.
   Neither Mathlib nor Physlib gives `Matrix.orthogonalGroup` a `LieGroup` instance; the spectrum
   the question asks for doesn't need one.
6. **To do**: `Evidence/Challenge.lean`: Goldstone's theorem for a Lie group plus the O(N)
   example, then `Evidence/Solution.lean`, then mark finished. Decide there how to state `dim H`
   (step 3; Mathlib has no closed-subgroup theorem) and explain it in `Basic.md`.

Next step: step 3 or step 5 (independent of each other).

## Notes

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
