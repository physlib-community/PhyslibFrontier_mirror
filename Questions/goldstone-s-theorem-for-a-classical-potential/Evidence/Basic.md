# Evidence: Goldstone's theorem for a classical potential

The question is stated in Lean in `Evidence/Challenge.lean`, as seven lemmas, and each is proved in
`Evidence/Solution.lean` from the library. The library files are under
`PhyslibFrontier/ClassicalMechanics/`.

## The question in Lean

The lemmas are in the namespace `GoldstoneTheorem`. The first four are about a smooth
finite-dimensional real Lie group `G` that acts on a finite-dimensional real vector space `E` by a
smooth representation `ρ`. In the first, third and fourth, `V` is a smooth potential on `E` with
`V(ρ(g) φ) = V(φ)` for all `g` and `φ`, and `φ₀` is a local minimum of `V`. A global minimum is a
local one. The third and fourth also use an inner product on `E`, which the mass matrix `M` needs.

- `fderiv_fderiv_symmetryGenerator_apply_eq_zero`: `∂²V(φ₀)(T φ₀, χ) = 0` for every generator `T` of
  the Lie algebra and every `χ`. So `T φ₀` lies in the kernel of the Hessian, the first claim of the
  question. It uses no inner product on `E`.
- `mem_unbrokenGenerators_iff_exists_curve`: `T φ₀ = 0` for the generator `T` of `X` exactly when
  `X = γ'(0)` for a curve `γ` with `γ(0) = 1` that is `C¹` at `0` and stays in the stabiliser `H` for
  `t` near `0`. So `𝔥 = {X | T φ₀ = 0}` is the Lie algebra of `H`.
- `finrank_sub_finrank_unbrokenGenerators_le_card_eigenvalues_eq_zero`: at least `dim G − dim 𝔥` of
  the eigenvalues of `M`, counted with multiplicity, are zero.
- `finrank_sub_finrank_le_card_eigenvalues_eq_zero`: at least `dim G − dim H` of them are zero, where
  `H` is an embedded submanifold of `G` and `dim H` is its dimension as a manifold.

The last three lemmas are the example `V(φ) = λ(‖φ‖² − v²)²` on `ℝᴺ`, with `λ > 0` and `v > 0`. The
last two assume `N ≥ 1` and that `φ₀` is a global minimum of `V`.

- `potential_linearIsometryEquiv_apply`: `V(U φ) = V(φ)` for every `U` in O(N).
- `finrank_eigenspace_massMatrix_potential_zero`: the modes with `M ψ = 0` form a space of dimension
  `N − 1`.
- `finrank_eigenspace_massMatrix_potential_massive`: the modes with `M ψ = 8λv² ψ` form a space of
  dimension 1.

## Why this is the question

- The question's `dim H` is the dimension of the stabiliser. The dimension of a Lie group is the
  dimension of its Lie algebra. The second lemma identifies the Lie algebra of `H` as `𝔥`, so the
  third lemma is the question's count, with no assumption on `H`.
- The fourth lemma is the same count with `dim H` read as the dimension of a manifold. It assumes
  that `H` has a manifold structure for which the inclusion `H → G` is a `C¹` embedding. By the
  closed subgroup theorem the stabiliser always has one, since it is closed. That theorem is not in
  Mathlib, and it is not proved here.
- The eigenvalues of `M` depend on the inner product, which is that of the kinetic term `½‖∂φ‖²`. The
  number of zero eigenvalues doesn't, since it is the dimension of the kernel of the Hessian.
- The signs of `λ` and `v` make the vacuum of the example a sphere of radius `v`, as the question's
  masses need. For `λ < 0` the potential has no minimum, and for `v = 0` every mode is massless.

## The library definitions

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

## What the library proves for a Lie group

Assume that `ρ` is differentiable at the identity (true for a smooth representation), that `V` is
`C²`, that `V(ρ(g) φ) = V(φ)` for all `g` and `φ`, and that `∂V(φ₀) = 0`, which holds at a minimum
(`IsLocalMin.fderiv_eq_zero`). A smooth potential, as in the question, is `C²`.

- `isInfinitesimalSymmetry_symmetryGenerator` (`SymmetryGenerator/Basic.lean`): every generator
  `T = dρ₁(X)` satisfies `∂V(φ)(T φ) = 0` for all `φ`. It needs only that `V` is differentiable.
- `ClassicalMechanics.fderiv_fderiv_symmetryGenerator_apply_eq_zero`
  (`SymmetryGenerator/GoldstoneTheorem.lean`): `∂²V(φ₀)(T φ₀, χ) = 0` for every generator `T` and
  every `χ`. This is the first claim of the question.
- `symmetryGenerator_goldstone_theorem` (same file): for a complete inner product space `E`,
  `M (T φ₀) = 0` for every generator `T`.
- `finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix` (same file):
  for finite-dimensional `E` and `G`, `dim G − dim 𝔥 ≤ dim ker M`, where
  `𝔥 = {X | dρ₁(X) φ₀ = 0}`.

## What the library proves for the stabiliser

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

## What the library proves for given generators

The results above rest on these, which need no group. Assume `V` is `C²` at `φ₀` and `∂V(φ₀) = 0`,
which holds at a minimum (`IsLocalMin.fderiv_eq_zero`).

- `IsInfinitesimalSymmetry.fderiv_fderiv_apply_eq_zero`
  (`InfinitesimalSymmetry/GoldstoneTheorem.lean`): for an infinitesimal symmetry `T`,
  `∂²V(φ₀)(T φ₀, χ) = 0` for every `χ`. The proof differentiates `∂V(φ)(Tφ) = 0`, giving
  `∂²V(φ₀)(ψ, Tφ₀) + ∂V(φ₀)(Tψ) = 0`
  (`IsInfinitesimalSymmetry.fderiv_fderiv_apply_add_fderiv_apply_eq_zero`).
- `IsInfinitesimalSymmetry.goldstone_theorem` (same file, with `goldstone_theorem_of_isLocalMin` for a
  local minimum): `M (T φ₀) = 0`.
- `goldstoneModes_le_ker_massMatrix` (`GoldstoneModes/Massless.lean`): if every `ρ X` is an
  infinitesimal symmetry, every `ρ X φ₀` lies in `ker M`.
- `finrank_goldstoneModes_le_finrank_ker_massMatrix` (same file): for finite-dimensional `E`,
  `dim (goldstoneModes) ≤ dim ker M`.

Since `M` is symmetric, `dim ker M` is the number of zero eigenvalues of `M` counted with
multiplicity (`card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker` in `MassMatrix/Basic.lean`).

## What the library proves for the O(N) example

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

All library names are in the namespace `ClassicalMechanics`, and those of the example in
`ClassicalMechanics.LinearSigmaModel`.

## What is not shown

- That the stabiliser `H` is an embedded submanifold of `G`. This is the closed subgroup theorem. It
  is a hypothesis of the fourth lemma only.
- For the O(N) example, the link to the general theorem. The masses are computed directly, and the
  generators of O(N) are not identified in Lean. The question asks only for the masses.

## References

- J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127, 965 (1962),
  https://doi.org/10.1103/PhysRev.127.965.
- M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1 (including the
  O(N) linear sigma model).
- C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Sections 1.5.2 and 1.5.3, https://arxiv.org/abs/hep-th/9808176.
