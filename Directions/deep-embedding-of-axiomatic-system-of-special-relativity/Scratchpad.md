# Deep embedding of special relativity: scratchpad

## Reading of the direction

"Deep embedding" is taken literally: the axioms are data (sentences of a first-order language from
Mathlib's `ModelTheory`), spacetimes are structures for that language, and Physlib's `SpaceTime d`
is proved to be a model. A Lean `structure` with the axioms as fields would be a shallow embedding.

Main source so far: Giulini, math-ph/0602018, sections 3 and 5.2. The arXiv PDF could not be decoded
by the web fetch tool; the HTML version at ar5iv.labs.arxiv.org could.

## Done

The axiom system, in `PhyslibFrontier/Relativity/Causality/CausalLanguage/`. Its names are in the
namespace `FirstOrder.Language`, following Mathlib's `Language.order` and `partialOrderTheory`:

- `Basic.lean`: `Language.causal`, with one primitive statement (`q` is in the causal future of
  `p`), and isomorphisms `M ≃[Language.causal] N`, which preserve all formulas.
- `FutureLightCone.lean`, `ChronologicalFuture.lean`: both are *defined* from the causal order, with
  a formula (`futureLightConeFormula`, `chronologicalFutureFormula`) and a `realize_...` lemma.
- `CausalTheory.lean`: five axioms (`causal.Axiom`, `causalTheory`) and what follows in every model:
  the laws of a Kronheimer-Penrose causal space, and that each of the three relations determines the
  others.
- `NullHyperplane.lean`: the null hyperplane of a light ray, also defined from the causal order with
  a formula. So the causal order determines orthogonality to light signals.
- `CausalStructure.lean`: `SpaceTime (d + 1) ⊨ causalTheory`, and the defined light cone,
  chronological future and null hyperplane are the usual ones. False for `SpaceTime 0` (no light
  signals), hence `d + 1`. Translations and Physlib's orthochronous `LorentzGroup` preserve every
  formula. Sections E and F show what every automorphism `g : SpaceTime (d + 1) ≃[Language.causal]
  SpaceTime (d + 1)` preserves: light cones, chronological futures, orthogonality to light signals,
  and (if `g 0 = 0`) parallel light rays.
- `DilationLorentzTranslation.lean`: `dilationLorentzTranslation`, the automorphism
  `p ↦ c • Λ • p + a`, which determines `c`, `Λ` and `a`. Section B:
  composition and inverses (`dilationLorentzTranslation_mul_dilationLorentzTranslation`,
  `inv_dilationLorentzTranslation`, `dilationLorentzTranslation_one`). Section C:
  `exists_dilationLorentzTranslation_apply_eq_and_apply_eq`, if two pairs of events have the same
  causal relation, then such an automorphism maps one pair to the other, in every dimension.
  Section D: the Alexandrov-Zeeman theorem
  (Giulini, Theorem 4), `alexandrov_zeeman_theorem`: for `SpaceTime (d + 2)` every
  automorphism is a `dilationLorentzTranslation`. No continuity is assumed.
- `OrthochronousPoincareSubgroup.lean`: `orthochronousPoincareSubgroup d`, the automorphisms which
  preserve the Minkowski interval. They are exactly `p ↦ Λ • p + a` with `Λ` orthochronous, in
  every dimension, without Alexandrov-Zeeman
  (`mem_..._iff_exists_eq_dilationLorentzTranslation`). The step "a surjective map preserving the
  interval is `Λ • p + a`" is
  `exists_forall_eq_smul_add_of_surjective_of_minkowskiProduct_sub_sub_self_eq` in
  `Tensors/RealTensor/Vector/MinkowskiProduct.lean`.
- `ToCausalAutomorphism.lean`: this project's `ISL(2, ℂ)` acts by causal automorphisms,
  `Lorentz.ISL2C.toCausalAutomorphism`, with its kernel `{⟨0, 1⟩, ⟨0, -1⟩}` and its range, the
  restricted Poincaré transformations.
- `Mathematics/ForMathlib/ModelTheory/Automorphism.lean`: the `Group` instance on `M ≃[L] M` for
  any first-order language (product is `comp`, inverse `symm`), with `mul_apply` etc.
- `DilationLorentzTranslationSubgroup.lean`: `dilationLorentzTranslationSubgroup d`, the
  orthochronous Poincaré group with dilations inside the automorphism group, with
  `mem_..._iff`, and `dilationLorentzTranslationSubgroup_eq_top` (Alexandrov-Zeeman for groups,
  `SpaceTime (d + 2)`). Physlib has no Poincaré group; PhyslibAlpha's may not be imported.
- `PrincipleOfRelativity.lean`: what a formula can say about one or two events. A formula about one
  event is true for every event or for none (`realize_const_iff`). A formula about two events
  depends only on their causal relation (`realize_pair_iff_of_causallyFollows_iff`). Two pairs of
  events satisfy the same formulas if and only if a `dilationLorentzTranslation` maps one to the
  other (needs `d + 1`). So no formula expresses a given positive proper time, or absolute
  simultaneity. This does not use the Alexandrov-Zeeman theorem.
- `CausalStructure.lean`, sections G and H: the steps of that proof, for an automorphism `g` with
  `g 0 = 0`. For lightlike `w`, `⟪g x, g w⟫ₘ = k_w * ⟪x, w⟫ₘ`
  (`exists_pos_forall_minkowskiProduct_map_eq_mul`; additivity from `map_smul_add_smul`, positivity
  from chronological futures, then `AddMonoidHom.apply_eq_mul_apply_one_of_pos` in
  `Mathematics/ForMathlib/Real/AddMonoidHom.lean`, an additive map of `ℝ` positive on positive
  numbers is linear). Then `g` is linear
  (`map_add_of_map_zero`, `map_smul_of_map_zero`), `k_w` is one constant, and
  `exists_pos_isOrthochronous_forall_map_eq_smul_smul` gives the Lorentz transformation. This
  replaces the old file `AlexandrovZeeman.lean` of change 95, which is no longer needed.
- `Tensors/RealTensor/Vector/MinkowskiProduct.lean`: `minkowskiProduct_basis_inl_left`; with
  `LorentzGroup.smul_timeComponent_eq_toVector_minkowskiProduct` and `isOrthochronous_inv_iff` it
  shows orthochronicity without unfolding `LorentzGroup.toVector` (a reviewer asked for this).

Supporting results about Physlib's own definitions, in `PhyslibFrontier/Relativity/`:

- `Causality/FutureLightConeBoundary.lean`, `Causality/InteriorFutureLightCone.lean`,
  `Causality/CausallyFollows.lean`: the three relations as `‖Δx‖ = Δt`, `<` and `≤`. Use these three
  lemmas first; most proofs are then short. The first two files also have the characterization by
  the Minkowski product (`mem_..._iff`).
- `Causality/FutureLightConeBoundary.lean`, section C: future-directed lightlike vectors, that is
  nonzero vectors in `futureLightConeBoundary 0`. Every vector is a combination of two of them.
- `Causality/InteriorFutureLightCone.lean`, section D: orthogonality to a light signal in terms of
  cause and effect.
- `Causality/CausallyRelated.lean`: the light cone in terms of the causal order alone.
  Also `minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated`: spacelike separated means not
  causally related.
- `LorentzGroup/Reflection.lean`: the reflection along a vector which is not lightlike.
- `LorentzGroup/Boosts/Generalized.lean`: `exists_generalizedBoost_smul_eq`, Physlib's
  `generalizedBoost` relates any two future-directed timelike vectors with the same Minkowski square.
- `LorentzGroup/Orthochronous/Orbit.lean`: orthochronous Lorentz transformations between vectors
  with the same Minkowski square, in every dimension:
  `exists_isOrthochronous_smul_eq_of_minkowskiProduct_self_neg` (spacelike) and
  `exists_isOrthochronous_smul_eq_of_timeComponent_pos` (future-directed, not spacelike).
  Section C: the same for different Minkowski squares of the same sign, with a dilation.
- `Tensors/RealTensor/Vector/Basic.lean`: `timeComponent` and `spatialPart` of sums, `ofTimeSpace`.
- `Tensors/RealTensor/Vector/MinkowskiProduct.lean`: the Minkowski product of differences and
  multiples. `rw [map_sub]` picks the second argument first, so use these lemmas instead. Also: a
  linear map which rescales the Minkowski product is a dilation times a Lorentz transformation.
  `exists_pos_minkowskiProduct_smul_self_eq` rescales a vector to a given Minkowski square of the
  same sign.

- `DilationFactor.lean`: `dilationFactor` maps the group with dilations onto the positive reals.
  Its kernel is the orthochronous Poincaré group. For an orthochronous Poincaré transformation
  combined with a dilation, the ratio of transformed to original positive inertial proper time
  gives the dilation factor.
- `ProperTimeComparison.lean`: In at least two spatial dimensions all causal
  automorphisms preserve inertial proper time ratios, and preserving one positive reading suffices
  for membership in the Poincaré subgroup.

- `Causality/LightConeCoordinates.lean` identifies causal order in one spatial dimension with
  product order. `CausalLanguage/LightConeReparametrization.lean` lifts increasing bijections
  independently and exhibits a failure of timelike midpoint preservation. This proves
  `dilationLorentzTranslationSubgroup_one_ne_top` in `DilationLorentzTranslationSubgroup.lean`
  and nondefinability of timelike midpoints in `PrincipleOfRelativity.lean`.

- `CausalLanguage/ThreeLightDirections.lean` separates one from at least two spatial dimensions
  by a sentence requiring three incomparable receptions per flash. `Incompleteness.lean` proves
  `causalTheory.not_isComplete`. Geometry in `LightConeCoordinates` and `CausallyRelated`.

- `NullHyperplaneDimensionBound.lean` detects all spacetime dimension bounds among Minkowski
  spacetimes of positive spatial dimension. For exact spacetime dimension n combine the bound n
  with the negation of the bound n-1. `ElementaryEquivalence.lean` now classifies these models
  up to elementary equivalence. `FutureLightConeBoundary.lean` supplies a lightlike basis.

- `CausalLanguage/LightConeSwap.lean`: all causal automorphisms in one spatial dimension
  are independent increasing reparametrizations after an optional spatial reflection.
  `exists_map_eq_iff_lightConeCoordinates` covers arbitrary configurations. The product order
  decomposition is in `Mathematics/ForMathlib/Order/Hom/Prod.lean`.
  Its private coordinate lemmas and decomposition all live in `OrderIso`.

- `Order/Hom/Interpolation.lean` extends finite comparisons to order automorphisms.
  `CausalLanguage/FiniteConfigurations.lean` classifies finite configurations by the two light
  cone coordinate orders up to interchange and transfers formulas, including for timelike sequences.

- `SpaceAndTime/SpaceTime/IntervalRatio.lean` defines the ratios. `CausalLanguage/IntervalRatio.lean` classifies triples with a future timelike first pair by
  two interval ratios in at least two spatial dimensions. Matching ratios transfer every causal
  formula in any dimension. Equal ratios give simultaneity with the observer midpoint.

- `ParallelLightSignals.lean` and `TranslatedNullHyperplane.lean` define parallel light signals
  and orthogonality of arbitrary displacements to light signals by causal formulas. Their
  Minkowski interpretations hold in all positive spatial dimensions without fixing an origin.

- `NullParallelogram.lean` defines null parallelograms by a causal formula. In positive spatial
  dimension it proves unique completion from either a reflected path with timelike endpoints
  or two spacelike separated reflections of one flash, and computes the diagonal intervals.

- `CommonWavefronts.lean` and `EqualLightDisplacements.lean` compare parallel signals via an
  intermediate signal. In at least two spatial dimensions this defines equal nonzero future
  light displacements, unique transport and the midpoint test along a light ray.

- `EqualSignedLightDisplacements.lean`, `EqualDisplacements.lean`, `IsMidpoint.lean`: the affine
  structure is definable from the causal order in at least two spatial dimensions. Equal lightlike
  displacements may point to the future or the past, or vanish. Equal displacements split each
  one into two such pieces through intermediate events, and detect `s - r = q - p`. Midpoints
  are `midpoint ℝ p q`, and each pair of events has one. Each has a formula and isomorphisms
  preserve it.
- `EinsteinSimultaneous.lean`: Einstein's convention (light sent at `o`, reflected at `x`,
  received at `o'`, simultaneous with the midpoint `m`) is a causal formula. In at least two
  spatial dimensions `x - m` is orthogonal to `o' - o`.

## Next
- Converse of `EinsteinSimultaneous.minkowskiProduct_sub_sub_eq_zero`: every event `x ≠ m` with
  `x - m` orthogonal to a future timelike `o' - o` is a reflection for some round trip along the
  same line. It needs that a vector orthogonal to a timelike one is spacelike (or zero).
- Define "on the same inertial worldline" causally (collinear timelike displacements), so the
  whole simultaneity hyperplane of an observer becomes a causal formula without a fixed
  round trip. Then show causal automorphisms preserve it without Alexandrov-Zeeman.
- Triples without a timelike pair still need classification.

## Not done yet

- The version for double cones, without time orientation (Giulini, Theorem 5).
- Section 3 of Giulini as an axiom system of its own: homogeneity, isotropy and boosts give the
  Lorentz or the Galilei group. It needs sentences about velocities and real numbers, so a language
  with a second kind of object (numbers), as in the first-order axioms of Andréka, Madarász and
  Németi. Connect it to `LorentzGroup.boost` and Physlib's `GalileanGroup`.
- `causalTheory` does not single out Minkowski spacetime. Axioms for inertial observers and
  clocks are missing. Study non-Minkowski models of the dimension sentences.
- Existing results not yet derived from axioms: `SpaceTime.properTime`, the twin paradox, time
  dilation and length contraction. The causal language has no unit of time
  (`not_exists_formula_realize_iff_properTimeBetween_eq`), so they need a richer language with
  clocks, or statements about ratios of proper times.

## Review notes

- One definition per file, so each notion defined in the language has its own file.
- A lemma goes in the file of the most downstream definition in its statement, also for Physlib's
  own definitions: `interiorFutureLightCone` and `futureLightConeBoundary` come before
  `causallyFollows`, which comes before `causallyRelated`. `LorentzGroup` comes before
  `minkowskiProduct`: Physlib's `MinkowskiProduct.lean` uses `LorentzGroup`, and has
  `isLorentz_iff_toMatrix_mem_lorentzGroup`. Reviewers disagreed on this once; this order is the one
  in Physlib.
- Orthogonality is between vectors, so write "the vector from `p` to `x` is orthogonal to the light
  signal", not "the event is orthogonal".
- "Causal automorphism" means any bijection which preserves the causal order in both directions, so
  do not use it as the name of a special family such as `p ↦ c • Λ • p + a`. Avoid "Weyl
  transformation" for this family: it usually means a local rescaling of the metric.
- The docstring of a definition without a standard name says why the definition is needed.
- The overview mentions every key result, and the key results cover what the overview says.
- The name of a lemma includes its whole conclusion: both sides of an inequality
  (`..._le_timeComponent_sq_of_...`), both parts of a conjunction (`..._and_map_ne_zero`), and what
  an existence lemma finds (`exists_..._eq_smul_of_...`). A bare `..._iff` is only for unfolding a
  definition; otherwise name the right side too (`..._iff_not_causallyRelated`).
- Name lemmas about `minkowskiProduct` after Mathlib's lemmas about `inner`, for example
  `minkowskiProduct_sub_sub_self` after `inner_sub_sub_self`. In Mathlib, `sub_self` means `a - a`.
- Look for a lemma in Physlib under its own notions first, for example `LorentzGroup.toVector`. If
  Physlib already covers a special case, say so in the overview and use it in the proof.
- Every definition gets a `mem_..._iff` lemma, and proofs use it instead of unfolding. This includes
  Physlib's definitions, for example `causallyFollows_iff` and `causallyRelated_iff`.
- A lemma whose statement does not mention a definition goes elsewhere, even if its proof uses it.
- No colons which join two parts of a docstring. Write two sentences.
- No bare variable names in a docstring. Write "a reflection reverses the vector it is along", not
  "the reflection along `w` reverses `w`".
- Put a new language or theory in the `FirstOrder.Language` namespace, never in the root namespace.
- Split long proofs at their physical steps, and use standard terms ("future-directed lightlike
  vector") in every docstring.
- Each entry under "Key results" must make sense without the entry above it, so no "it" or "such an".
  State what a lemma shows in standard terms, not as a picture ("moving along a light ray becomes").
- Say in the overview and key results, not only in the docstring, when a result needs a dimension of
  space. A light signal ends at `p` and `q`; the light ray through them does not. A null hyperplane
  belongs to the light ray, so always write "the null hyperplane of the light ray through `p` and
  `q`".
- When adding a paragraph to an overview, read the whole overview again: only its last step may
  start with "Finally", and its order follows the sections of the file.
- Foundations first, applications in a later change.
- Use Mathlib's `Relations.reflexive` etc. for standard axioms.
