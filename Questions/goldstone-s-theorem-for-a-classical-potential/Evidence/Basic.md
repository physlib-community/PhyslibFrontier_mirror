# Evidence: Goldstone's theorem for a classical potential

There is no `Challenge.lean` yet. The library proves Goldstone's theorem for a Lie group that acts
linearly and leaves the potential invariant. It bounds the number of zero eigenvalues of the mass
matrix below by `dim G − dim H`, where the stabiliser `H` is a smoothly embedded submanifold of `G`.
It also finds the masses of the O(N) example. Files are under `PhyslibFrontier/ClassicalMechanics/`.

## Setting

- The field space `E` is a complete real inner product space (a real Hilbert space), as
  `massMatrix` and `goldstone_theorem` assume. It is finite-dimensional where dimensions are
  counted, and then it is automatically complete. The inner product is that of the kinetic term
  `½‖∂φ‖²`.
- `massMatrix V φ₀` (`MassMatrix/Basic.lean`) is the derivative of `∇V` at `φ₀`. For `V` of class
  `C²` at `φ₀`, `inner_massMatrix_apply` gives `⟪M ψ, χ⟫ = ∂²V(φ₀)(ψ, χ)`. So in an orthonormal
  basis `M_ij = ∂²V/∂φᵢ∂φⱼ (φ₀)`, the mass matrix of the question. It is symmetric
  (`massMatrix_isSymmetric`).
- `IsInfinitesimalSymmetry V T` (`InfinitesimalSymmetry/Basic.lean`) says that the linear map `T`
  leaves `V` invariant to first order, `∂V(φ)(T φ) = 0` for every `φ`. For differentiable `V` on
  a complete `E`, this holds exactly when `V(exp(tT) φ) = V(φ)` for all real `t` and all `φ`
  (`isInfinitesimalSymmetry_iff_forall_exp`).
- A Lie group `G` acts by a representation `ρ : G → End(E)`, a homomorphism `g ↦ ρ g` into the
  continuous linear maps. Its Lie algebra is `T₁G` (Mathlib's `GroupLieAlgebra`), so
  `dim T₁G = dim G`. `symmetryGenerator I ρ X` (`SymmetryGenerator/Basic.lean`) is the derivative
  `dρ₁(X)` of `ρ` at the identity, which is the question's generator `T`. Along a curve `γ` with
  `γ(0) = 1` and `γ'(0) = X`, it is `d/dt ρ(γ(t))` at `t = 0` (`hasDerivAt_symmetryGenerator`).
- The counting definitions take any linear map `ρ : 𝔤 → End(E)`, `X ↦ ρ X`, from a real vector
  space `𝔤`. For a Lie group this map is `symmetryGenerator I ρ`.
  `unbrokenGenerators ρ φ₀ = {X | ρ X φ₀ = 0}` (`UnbrokenGenerators/Basic.lean`) and
  `goldstoneModes ρ φ₀ = {ρ X φ₀ | X ∈ 𝔤}` (`GoldstoneModes/Basic.lean`). For finite-dimensional
  `𝔤`, `dim (goldstoneModes) + dim 𝔥 = dim 𝔤`
  (`finrank_goldstoneModes_add_finrank_unbrokenGenerators`).

## What is proved for a Lie group

Assume that `ρ` is differentiable at the identity (true for a smooth representation), that `V` is
`C²`, that `V(ρ(g) φ) = V(φ)` for all `g` and `φ`, and that `∂V(φ₀) = 0`, which holds at a minimum
(`IsLocalMin.fderiv_eq_zero`). A smooth potential, as in the question, is `C²`.

- `isInfinitesimalSymmetry_symmetryGenerator` (`SymmetryGenerator/Basic.lean`): every generator
  `T = dρ₁(X)` satisfies `∂V(φ)(T φ) = 0` for all `φ`. It needs only that `V` is differentiable.
- `symmetryGenerator_goldstone_theorem` (`SymmetryGenerator/GoldstoneTheorem.lean`): for complete
  `E`, `M (T φ₀) = 0` for every generator `T`. This is the first claim of the question.
- `finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix` (same file):
  for finite-dimensional `E` and `G`, `dim G − dim 𝔥 ≤ dim ker M`, where
  `𝔥 = {X | dρ₁(X) φ₀ = 0}`.

## What is proved for the stabiliser

`unbrokenSubgroup ρ φ₀` (`UnbrokenSubgroup/Basic.lean`) is the stabiliser
`H = {g | ρ(g) φ₀ = φ₀}`, a subgroup of `G`. It is closed when `ρ` is continuous
(`isClosed_unbrokenSubgroup`).

Assume that `G` is a Lie group of class `C³` without boundary, modelled on a complete space, and
that `ρ` is differentiable on all of `G`. A finite-dimensional smooth Lie group with a smooth
representation satisfies this. The first result needs nothing more.

- `mem_unbrokenGenerators_symmetryGenerator_iff_exists_curve` (`UnbrokenSubgroup/LieAlgebra.lean`):
  `dρ₁(X) φ₀ = 0` exactly when `X = γ'(0)` for a curve `γ` with `γ(0) = 1` that is `C¹` at `0` and
  has `γ(t) ∈ H` for all `t` near `0`. So `𝔥` is the Lie algebra of `H`.

For the next results, assume also that `H` has a manifold structure for which the inclusion `H → G`
is a `C¹` embedding (`IsSmoothEmbedding`). By the closed subgroup theorem, the stabiliser in a
finite-dimensional Lie group always has one. That theorem is not in Mathlib, so the structure is a
hypothesis. `dim H` is the dimension of the space on which this manifold is modelled.

- `range_mfderiv_unbrokenSubgroup_val_eq_unbrokenGenerators` and
  `finrank_unbrokenGenerators_symmetryGenerator` (same file): the tangent space `T₁H`, as a subspace
  of `T₁G`, is `𝔥`, and `dim 𝔥 = dim H`.
- `finrank_sub_finrank_le_card_eigenvalues_massMatrix_eq_zero`
  (`UnbrokenSubgroup/GoldstoneTheorem.lean`): let `E` and `G` be finite-dimensional, `V` of class
  `C²` with `V(ρ(g) φ) = V(φ)` for all `g` and `φ`, and `∂V(φ₀) = 0`. Then at least
  `dim G − dim H` of the eigenvalues of `M`, counted with multiplicity, are zero. This is the
  second claim of the question.

## What is proved for given generators

The results above rest on these, which need no group. Assume `V` is `C²` at `φ₀` and `∂V(φ₀) = 0`,
which holds at a minimum (`IsLocalMin.fderiv_eq_zero`).

- `IsInfinitesimalSymmetry.goldstone_theorem` (`InfinitesimalSymmetry/GoldstoneTheorem.lean`, with
  `goldstone_theorem_of_isLocalMin` for a local minimum): for an infinitesimal symmetry `T`,
  `M (T φ₀) = 0`, so `T φ₀` lies in the kernel of the Hessian. The proof differentiates `∂V(φ)(Tφ) = 0`,
  giving `∂²V(φ₀)(ψ, Tφ₀) + ∂V(φ₀)(Tψ) = 0`
  (`IsInfinitesimalSymmetry.fderiv_fderiv_apply_add_fderiv_apply_eq_zero`).
- `goldstoneModes_le_ker_massMatrix` (`GoldstoneModes/Massless.lean`): if every `ρ X` is an
  infinitesimal symmetry, every `ρ X φ₀` lies in `ker M`.
- `finrank_goldstoneModes_le_finrank_ker_massMatrix` (same file): for finite-dimensional `E`,
  `dim (goldstoneModes) ≤ dim ker M`.

Since `M` is symmetric, `dim ker M` is the number of zero eigenvalues of `M` counted with
multiplicity (`card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker` in `MassMatrix/Basic.lean`).

## What is proved for the O(N) example

`LinearSigmaModel N` (`LinearSigmaModel/Basic.lean`) holds the parameters `λ > 0` and `v > 0` of the
question's potential, as `coupling` and `vacuumExpectationValue`. The field `φ` takes values in `ℝᴺ`
with its Euclidean inner product. `potential` is `V(φ) = λ(‖φ‖² − v²)²`, exactly as in the question.

- `potential_linearIsometryEquiv_apply`: `V(U φ) = V(φ)` for every linear isometry `U` of `ℝᴺ`,
  that is for every element of O(N).
- `isMinOn_potential_iff`: for `N ≥ 1`, the minima of `V` are exactly the `φ₀` with `‖φ₀‖ = v`.
- `massMatrix_potential_apply` (`LinearSigmaModel/MassMatrix.lean`): at any `φ`,
  `M ψ = 8λ⟪φ, ψ⟫ φ + 4λ(‖φ‖² − v²) ψ`.

The remaining results are in the same file and assume `‖φ₀‖ = v`, so `φ₀` is a minimum. Then
`M ψ = 8λ⟪φ₀, ψ⟫ φ₀` (`massMatrix_potential_apply_of_norm_eq`).

- `eigenspace_massMatrix_potential_zero` and `finrank_eigenspace_massMatrix_potential_zero`: the
  massless modes, `M ψ = 0`, are the `ψ` orthogonal to `φ₀`. They form a space of dimension `N − 1`.
- `eigenspace_massMatrix_potential_massive` and `finrank_eigenspace_massMatrix_potential_massive`:
  the modes with `M ψ = 8λv² ψ` are the multiples of `φ₀`. They form a space of dimension 1.

The eigenvalues of `M` are the squared masses for the kinetic term `½‖∂φ‖²`. This is the
normalisation in which the question's mass squared is `8λv²`. The two dimensions add up to `N`, so
these are all the modes. This is the third claim of the question.

All names are in the namespace `ClassicalMechanics`, and those of the example in
`ClassicalMechanics.LinearSigmaModel`.

## What is not shown yet

- That the stabiliser `H` is an embedded submanifold of `G`. This is the closed subgroup theorem,
  and it is a hypothesis of the results on `dim H`.
- For the O(N) example, the link to the general theorem. The masses are computed directly, and the
  generators of O(N) are not identified in Lean.
- A Lean statement of the question (`Challenge.lean`) and its proof.

## References

- J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127, 965 (1962),
  https://doi.org/10.1103/PhysRev.127.965.
- M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1 (including the
  O(N) linear sigma model).
- C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Sections 1.5.2 and 1.5.3, https://arxiv.org/abs/hep-th/9808176.
