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
  `p ↦ c • Λ • p + a`, which determines `c`, `Λ` and `a`.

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
- `Tensors/RealTensor/Vector/Basic.lean`: `timeComponent` and `spatialPart` of sums, `ofTimeSpace`.
- `Tensors/RealTensor/Vector/MinkowskiProduct.lean`: the Minkowski product of differences and
  multiples. `rw [map_sub]` picks the second argument first, so use these lemmas instead. Also: a
  linear map which rescales the Minkowski product is a dilation times a Lorentz transformation.

## Next

- The Alexandrov-Zeeman theorem (Giulini, Theorem 4): for `SpaceTime (d + 2)` every automorphism is
  a `dilationLorentzTranslation`. It is proved, and was split off to keep the foundations
  reviewable. The file `CausalLanguage/AlexandrovZeeman.lean` is in patch set 2 of change 95 on
  Gerrit. It was last built on these foundations before some declarations were renamed, and needs
  these edits:
  - delete its section A, whose lemmas are now in section F of `CausalStructure.lean`;
  - import `Tensors.RealTensor.Vector.MinkowskiProduct` instead of
    `LorentzGroup.Orthochronous.Basic`;
  - use `Lorentz.Vector.exists_forall_eq_smul_of_minkowskiProduct_eq_mul` for
    `exists_lorentzGroup_forall_eq_smul`;
  - use `rw [LorentzGroup.isOrthochronous_iff_toVector_timeComponet_nonneg, LorentzGroup.toVector]`
    for `isOrthochronous_iff_smul_basis_timeComponent_nonneg`;
  - use `dilationLorentzTranslation` for `causalAutomorphism`, and import the file
    `DilationLorentzTranslation.lean` for `CausalAutomorphism.lean`;
  - use `exists_map_add_smul_sub_map_eq_smul` for `exists_map_add_smul_sub_map`;
  - where they occur, use these new names for the old ones: `minkowskiProduct_neg_neg` for
    `minkowskiProduct_neg_self`, `minkowskiProduct_sub_sub_self` for `minkowskiProduct_sub_self`,
    `minkowskiProduct_sub_sub_self_comm` for `minkowskiProduct_sub_self_comm`, and
    `map_mem_futureLightConeBoundary_zero_and_map_ne_zero` for
    `map_mem_futureLightConeBoundary_zero`;
  - start the first bullet of its proof sketch with "`g` preserves", not "It preserves".

  Its section B is about an arbitrary automorphism too, so consider putting its general lemmas in
  `CausalStructure.lean`. Then say in the overviews of `CausalTheory.lean` and
  `DilationLorentzTranslation.lean` that the theorem is proved.

  The proof needs no continuity and no fundamental theorem of affine geometry. Let `g 0 = 0`, and
  let `w` be lightlike. Null hyperplanes give `⟪g x, g w⟫ₘ = φ ⟪x, w⟫ₘ`. The function `φ` is
  additive by `map_smul_add_smul` and `exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero`,
  and monotone by `minkowskiProduct_pos_of_mem_interiorFutureLightCone`. So `φ` is multiplication by
  a constant, which is the same for all `w`. Then `g` is linear by
  `eq_zero_of_forall_minkowskiProduct_eq_zero`, and
  `exists_forall_eq_smul_of_minkowskiProduct_eq_mul` gives the Lorentz transformation.
- The principle of relativity: no formula distinguishes two events or two inertial observers, and
  proper time is not expressible. Now this only needs `dilationLorentzTranslation`. An earlier
  version, with the support file `Special/ProperTime.lean`, is in patch set 2 of change 94 on
  Gerrit, under the old names `causalLanguage` and `CausalAxiom` (now `FirstOrder.Language.causal`
  and `FirstOrder.Language.causal.Axiom`). Use `mem_interiorFutureLightCone_iff` there instead of
  unfolding. Its file `CausalAutomorphism.lean` (the affine case) is not needed, because the full
  theorem covers it.
- A `Group` instance on `SpaceTime d ≃[Language.causal] SpaceTime d` (Mathlib has `refl`, `symm` and
  `comp` only). With the Alexandrov-Zeeman theorem and `dilationLorentzTranslation_inj`, it is the
  orthochronous Poincaré group with dilations. Physlib itself has no Poincaré group; the one in
  PhyslibAlpha may not be imported.

## Not done yet

- The counterexample to Alexandrov-Zeeman for `SpaceTime 1` (Giulini, section 5.2): stretch the two
  light cone coordinates with an increasing bijection of the real numbers.
- The version for double cones, without time orientation (Giulini, Theorem 5).
- Section 3 of Giulini as an axiom system of its own: homogeneity, isotropy and boosts give the
  Lorentz or the Galilei group. It needs sentences about velocities and real numbers, so a language
  with a second kind of object (numbers), as in the first-order axioms of Andréka, Madarász and
  Németi. Connect it to `LorentzGroup.boost` and Physlib's `GalileanGroup`.
- `causalTheory` does not single out Minkowski spacetime. Axioms for the dimension, and for inertial
  observers and clocks, are missing.
- Existing results not yet derived from axioms: `SpaceTime.properTime`, the twin paradox, time
  dilation and length contraction.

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
  an existence lemma finds (`exists_..._eq_smul_of_...`).
- Name lemmas about `minkowskiProduct` after Mathlib's lemmas about `inner`, for example
  `minkowskiProduct_sub_sub_self` after `inner_sub_sub_self`. In Mathlib, `sub_self` means `a - a`.
- Look for a lemma in Physlib under its own notions first, for example `LorentzGroup.toVector`.
- Every definition gets a `mem_..._iff` lemma, and proofs use it instead of unfolding.
- Put a new language or theory in the `FirstOrder.Language` namespace, never in the root namespace.
- Split long proofs at their physical steps, and use standard terms ("future-directed lightlike
  vector") in every docstring.
- Each entry under "Key results" must make sense without the entry above it, so no "it" or "such an".
  State what a lemma shows in standard terms, not as a picture ("moving along a light ray becomes").
- Say in the overview and key results, not only in the docstring, when a result needs a dimension of
  space. A light signal ends at `p` and `q`; the light ray through them does not. A null hyperplane
  belongs to the light ray, so always write "the null hyperplane of the light ray through `p` and
  `q`".
- Foundations first, applications in a later change.
- Use Mathlib's `Relations.reflexive` etc. for standard axioms.
