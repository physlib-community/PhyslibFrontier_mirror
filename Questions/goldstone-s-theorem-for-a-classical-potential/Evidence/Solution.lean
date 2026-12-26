/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
import PhyslibFrontier
/-!

# Solution: Goldstone's theorem for a classical potential

The potential `V` is a smooth function on a finite-dimensional real vector space `E`. The Lie group
`G` acts on `E` by the smooth representation `ρ`, and leaves the potential invariant,
`V (ρ g φ) = V φ`. The configuration `φ₀` is a minimum of `V`. The coordinates of `G` take their
values in `F`, so `dim G` is `finrank ℝ F`.

An element `X` of the Lie algebra `GroupLieAlgebra 𝓘(ℝ, F) G` has the generator
`T = symmetryGenerator 𝓘(ℝ, F) ρ X`, the derivative of `ρ` at the identity in the direction `X`.
The Hessian of `V` at `φ₀` is the second derivative `fderiv ℝ (fderiv ℝ V) φ₀`. With an inner
product on `E`, the mass matrix `massMatrix V φ₀` is the symmetric linear map with matrix elements
`∂²V(φ₀)(ψ, χ)`.

The stabiliser `H` of `φ₀` is `unbrokenSubgroup ρ φ₀`, the subgroup of all `g` with `ρ g φ₀ = φ₀`.
Its Lie algebra `𝔥` is `unbrokenGenerators (symmetryGenerator 𝓘(ℝ, F) ρ) φ₀`, the space of all `X`
with `T φ₀ = 0`.

The first lemma is the kernel of the Hessian. The second shows that `𝔥` is the Lie algebra of `H`,
the space of velocities at the identity of the curves in `H`. The next two count the zero
eigenvalues of the mass matrix. One takes `dim H` to be the dimension of the Lie algebra of `H`. The
other takes it to be the dimension of `H` as an embedded submanifold of `G`, which the closed
subgroup theorem provides. That theorem is not in Mathlib, so the submanifold is a hypothesis there.

The last three lemmas are the O(N) example. In Lean `S.potential` is the potential
`λ (‖φ‖² - v²)²` on `ℝᴺ`, with `λ > 0` the coupling `S.coupling` and `v > 0` the vacuum expectation
value `S.vacuumExpectationValue`. The modes of mass squared `m²` are the eigenvectors of the mass
matrix with eigenvalue `m²`.

The lemmas are those of `Challenge.lean`, each proved from a result of the library.

-/

namespace GoldstoneTheorem

open ClassicalMechanics Manifold Module
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace F G] [Group G]

/-- Goldstone's theorem for a classical potential. For every generator `T` of a Lie group that
leaves the smooth potential `V` invariant, `T φ₀` lies in the kernel of the Hessian of `V` at a
minimum `φ₀`. -/
lemma fderiv_fderiv_symmetryGenerator_apply_eq_zero
    [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : G →* E →L[ℝ] E} {V : E → ℝ} {φ₀ : E} (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E) ∞ ρ)
    (hV : ContDiff ℝ ∞ V) (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : IsLocalMin V φ₀)
    (X : GroupLieAlgebra 𝓘(ℝ, F) G) :
    fderiv ℝ (fderiv ℝ V) φ₀ (symmetryGenerator 𝓘(ℝ, F) ρ X φ₀) = 0 :=
  ClassicalMechanics.fderiv_fderiv_symmetryGenerator_apply_eq_zero
    (hρ.mdifferentiable (by simp) 1) (hV.of_le (by simp)) hVρ hφ₀.fderiv_eq_zero X

/-- The space `𝔥` of unbroken generators is the Lie algebra of the stabiliser `H` of the
configuration `φ₀`. Its elements are the velocities at the identity of the continuously
differentiable curves `γ` that stay in `H` near the identity. -/
lemma mem_unbrokenGenerators_iff_exists_curve
    [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : G →* E →L[ℝ] E} {φ₀ : E} (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E) ∞ ρ)
    (X : GroupLieAlgebra 𝓘(ℝ, F) G) :
    X ∈ unbrokenGenerators (symmetryGenerator 𝓘(ℝ, F) ρ) φ₀ ↔
      ∃ γ : ℝ → G, γ 0 = 1 ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 γ 0 ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ 0 (ContinuousLinearMap.toSpanSingleton ℝ X) ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ unbrokenSubgroup ρ φ₀ :=
  have : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) G := .of_le (n := ∞) (by simp)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  mem_unbrokenGenerators_symmetryGenerator_iff_exists_curve (hρ.mdifferentiable (by simp))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* E →L[ℝ] E} {V : E → ℝ} {φ₀ : E}

/-- The mass matrix at a minimum `φ₀` of an invariant potential `V` has at least
`dim G - dim 𝔥` zero eigenvalues, counted with multiplicity, where `𝔥` is the Lie algebra of the
stabiliser of `φ₀`. -/
lemma finrank_sub_finrank_unbrokenGenerators_le_card_eigenvalues_eq_zero
    [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ G]
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E) ∞ ρ) (hV : ContDiff ℝ ∞ V)
    (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : IsLocalMin V φ₀) :
    finrank ℝ F - finrank ℝ (unbrokenGenerators (symmetryGenerator 𝓘(ℝ, F) ρ) φ₀) ≤
      Finset.card {i | (massMatrix_isSymmetric (φ₀ := φ₀)
        (hV.of_le (by simp)).contDiffAt).eigenvalues rfl i = 0} := by
  rw [card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker (hV.of_le (by simp)).contDiffAt]
  exact finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix
    (hρ.mdifferentiable (by simp) 1) (hV.of_le (by simp)) hVρ hφ₀.fderiv_eq_zero

/-- The mass matrix at a minimum `φ₀` of an invariant potential `V` has at least
`dim G - dim H` zero eigenvalues, counted with multiplicity. Here the stabiliser `H`
of `φ₀` is an embedded submanifold of `G` with coordinates in `F'`, and the embedding is
continuously differentiable. -/
lemma finrank_sub_finrank_le_card_eigenvalues_eq_zero
    [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ G]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [ChartedSpace F' (unbrokenSubgroup ρ φ₀)]
    (hH : IsSmoothEmbedding 𝓘(ℝ, F') 𝓘(ℝ, F) 1 (Subtype.val : unbrokenSubgroup ρ φ₀ → G))
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E) ∞ ρ) (hV : ContDiff ℝ ∞ V)
    (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : IsLocalMin V φ₀) :
    finrank ℝ F - finrank ℝ F' ≤
      Finset.card {i | (massMatrix_isSymmetric (φ₀ := φ₀)
        (hV.of_le (by simp)).contDiffAt).eigenvalues rfl i = 0} :=
  have : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) G := .of_le (n := ∞) (by simp)
  finrank_sub_finrank_le_card_eigenvalues_massMatrix_eq_zero (hρ.mdifferentiable (by simp))
    hH (hV.of_le (by simp)) hVρ hφ₀.fderiv_eq_zero rfl

variable {N : ℕ} (S : LinearSigmaModel N)

/-- The potential `λ (‖φ‖² - v²)²` is invariant under O(N), the group of linear isometries `U` of
the fields. -/
lemma potential_linearIsometryEquiv_apply
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N)) : S.potential (U φ) = S.potential φ :=
  S.potential_linearIsometryEquiv_apply U φ

/-- At a minimum `φ₀` of the potential `λ (‖φ‖² - v²)²` of `N ≥ 1` fields, there are `N - 1`
independent massless modes. -/
lemma finrank_eigenspace_massMatrix_potential_zero [NeZero N] {φ₀ : EuclideanSpace ℝ (Fin N)}
    (hφ₀ : IsMinOn S.potential Set.univ φ₀) :
    finrank ℝ (End.eigenspace
      (massMatrix S.potential φ₀ : End ℝ (EuclideanSpace ℝ (Fin N))) 0) = N - 1 :=
  S.finrank_eigenspace_massMatrix_potential_zero (S.isMinOn_potential_iff.mp hφ₀)

/-- At a minimum `φ₀` of the potential `λ (‖φ‖² - v²)²` of `N ≥ 1` fields, there is one independent
mode of mass squared `8 λ v²`. -/
lemma finrank_eigenspace_massMatrix_potential_massive [NeZero N] {φ₀ : EuclideanSpace ℝ (Fin N)}
    (hφ₀ : IsMinOn S.potential Set.univ φ₀) :
    finrank ℝ (End.eigenspace (massMatrix S.potential φ₀ : End ℝ (EuclideanSpace ℝ (Fin N)))
      (8 * S.coupling * S.vacuumExpectationValue ^ 2)) = 1 :=
  S.finrank_eigenspace_massMatrix_potential_massive (S.isMinOn_potential_iff.mp hφ₀)

end GoldstoneTheorem
