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
   (Review asked for one key definition per file, each key definition in its own folder, and
   Goldstone's theorem named `goldstone_theorem`. Review also asked that every lemma sit under a
   definition its statement mentions: a lemma stated as `dim 𝔤 − dim 𝔥 ≤ dim ker M` doesn't
   mention `goldstoneModes`, so it can't live in `GoldstoneModes/`. The challenge can get that
   form in one line: rewrite with `finrank_goldstoneModes_add_finrank_unbrokenGenerators`,
   `Nat.add_sub_cancel`, then `finrank_goldstoneModes_le_finrank_ker_massMatrix`.)
2. Sources of infinitesimal symmetries. First, one-parameter groups: `of_exp_smul`, if `V` is
   differentiable and `V (NormedSpace.exp (t • T) φ) = V φ` for all `t, φ`, then
   `IsInfinitesimalSymmetry V T` (left out of the first change for size; a working proof:
   `HasDerivAt.clm_apply (hasDerivAt_exp_smul_const (𝕂 := ℝ) T 0) (hasDerivAt_const 0 φ)`,
   then `HasFDerivAt.comp_hasDerivAt`, then uniqueness against `hasDerivAt_const`).
   Then Lie groups. For a Lie group `G` (Mathlib `LieGroup I ⊤ G`, Lie algebra
   `GroupLieAlgebra I G`, the tangent space at `1`) and a smooth representation
   `ρ : G →* (E →L[ℝ] E)` with `V (ρ g φ) = V φ`, show that `mfderiv I 𝓘(ℝ, E →L[ℝ] E) ρ 1 X`
   is an infinitesimal symmetry (`g ↦ V (ρ g φ)` is constant, so its `mfderiv` at `1` vanishes;
   chain rule). Then the generators are `ρ' = mfderiv … ρ 1` as a linear map from
   `GroupLieAlgebra I G`, `dim G = finrank` of the model space.
   Also: number of zero eigenvalues of the symmetric `M`, counted with multiplicity
   (`LinearMap.IsSymmetric.eigenvalues`), equals `finrank (ker M)`.
3. Write `Evidence/Challenge.lean`: Goldstone's theorem for a Lie group (step 2 statement) plus
   the O(N) example. The stabiliser `H`'s Lie algebra is taken as the unbroken generators
   `{X | T_X φ₀ = 0}` (Mathlib has no closed-subgroup theorem); explain in `Basic.md`.
4. O(N) example, `E = EuclideanSpace ℝ (Fin N)`, `V φ = λ (‖φ‖² − v²)²` with `λ > 0`:
   minima are `‖φ₀‖ = v`; `∂²V(φ₀)(ψ, χ) = 8λ⟪φ₀, ψ⟫⟪φ₀, χ⟫`, so `M = 8λ φ₀ φ₀ᵀ`:
   eigenvalue `8λv²` on `φ₀`, `0` on `φ₀⊥` (`N − 1` modes). The O(N) generators are the
   antisymmetric matrices.
5. `Evidence/Solution.lean`, then mark finished.

Next step: step 2 (still to do), then steps 3 to 5.

## Notes

- In this Mathlib, `HasDerivAt`/`HasFDerivAt` unfold to `HasFDerivAtFilter`, so dot notation
  such as `h.clm_apply` or `h.comp_hasDerivAt` fails: write `HasFDerivAt.clm_apply h …`.
- `InnerProductSpace.toDual ℝ E` is conjugate-linear in type even over `ℝ`; `massMatrix/Basic`
  builds the real-linear `StrongDual ℝ E →L[ℝ] E` by hand inside a proof.
- `docs/references.bib` can't be edited by the question task; the original paper
  (Goldstone, Salam, Weinberg 1962, doi:10.1103/PhysRev.127.965) has no entry yet, so the
  library cites Peskin & Schroeder Section 11.1 (`peskin_schroeder_qft`). `landau_mechanics`
  is only a comment in the bib file, not an entry, so CI rejects it.
- The Goldstone argument only needs a critical point (`fderiv ℝ V φ₀ = 0`); a minimum gives it
  by `IsLocalMin.fderiv_eq_zero`.
