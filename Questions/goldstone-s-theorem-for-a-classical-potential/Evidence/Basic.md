# Evidence: Goldstone's theorem for a classical potential

There is no `Challenge.lean` yet. The library proves the infinitesimal form of Goldstone's
theorem, for a symmetry given by its generators. Files are under
`PhyslibFrontier/ClassicalMechanics/`.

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
  leaves `V` invariant to first order, `∂V(φ)(T φ) = 0` for every `φ`. This is what invariance
  under `exp(tT)` gives for a generator `T` of the Lie algebra (not yet proved in Lean).
- The generators are a linear map `ρ : 𝔤 → End(E)`, `X ↦ ρ X`, from a real vector space `𝔤`.
  `unbrokenGenerators ρ φ₀ = {X | ρ X φ₀ = 0}` (`UnbrokenGenerators/Basic.lean`) and
  `goldstoneModes ρ φ₀ = {ρ X φ₀ | X ∈ 𝔤}` (`GoldstoneModes/Basic.lean`). For finite-dimensional
  `𝔤`, `dim (goldstoneModes) + dim 𝔥 = dim 𝔤`
  (`finrank_goldstoneModes_add_finrank_unbrokenGenerators`).

## What is proved

Assume `V` is `C²` at `φ₀` and `∂V(φ₀) = 0`, which holds at a minimum
(`IsLocalMin.fderiv_eq_zero`).

- `IsInfinitesimalSymmetry.goldstone_theorem` (`InfinitesimalSymmetry/GoldstoneTheorem.lean`,
  with `goldstone_theorem_of_isLocalMin` for a local minimum): for an infinitesimal symmetry `T`,
  `M (T φ₀) = 0`, so `T φ₀` lies in the kernel of the Hessian. This is the first claim of the
  question in infinitesimal form. It holds for any linear `T` with `∂V(φ)(Tφ) = 0` for all `φ`.
  That a generator of a Lie group `G` leaving `V` invariant gives such a `T` is not yet proved
  in Lean. The proof differentiates `∂V(φ)(Tφ) = 0`, giving `∂²V(φ₀)(ψ, Tφ₀) + ∂V(φ₀)(Tψ) = 0`
  (`IsInfinitesimalSymmetry.fderiv_fderiv_apply_add_fderiv_apply_eq_zero`).
- `goldstoneModes_le_ker_massMatrix` (`GoldstoneModes/Massless.lean`): if every `ρ X` is an
  infinitesimal symmetry, every `ρ X φ₀` lies in `ker M`.
- `finrank_goldstoneModes_le_finrank_ker_massMatrix` (same file): for finite-dimensional `E`,
  `dim (goldstoneModes) ≤ dim ker M`. Together with
  `finrank_goldstoneModes_add_finrank_unbrokenGenerators`, for finite-dimensional `𝔤` this gives
  `dim 𝔤 − dim 𝔥 ≤ dim ker M`, with `𝔥` the unbroken generators. This combined inequality follows
  from the two lemmas in one line, but is not itself stated as a single Lean lemma.

All names are in the namespace `ClassicalMechanics`. Since `M` is symmetric, `dim ker M` is the
number of zero eigenvalues of `M` counted with multiplicity; this is not proved in Lean yet.

## What is not shown yet

- Lie groups. A Lie group `G` acting linearly on `E` with `V` invariant, or a one-parameter group
  `exp(tT)`, is not yet connected to the generators. `𝔥` is defined as `{X | ρ X φ₀ = 0}`, the
  usual description of the Lie algebra of the stabiliser `H`, not via `H` itself.
- The count of zero eigenvalues of `M`, rather than `dim ker M`.
- The O(N) example `V = λ(|φ|² − v²)²`.
- A Lean statement of the question (`Challenge.lean`) and its proof.

## References

- J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127, 965 (1962),
  https://doi.org/10.1103/PhysRev.127.965.
- M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1.
