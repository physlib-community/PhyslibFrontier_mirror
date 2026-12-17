# Deep embedding of special relativity: scratchpad

## Reading of the direction

"Deep embedding" is taken literally: the axioms are data (sentences of a first-order language from
Mathlib's `ModelTheory`), spacetimes are structures for that language, and Physlib's `SpaceTime d`
is proved to be a model. A Lean `structure` with the axioms as fields would be a shallow embedding.

Main source so far: Giulini, math-ph/0602018, sections 3 and 5.2. The arXiv PDF could not be
decoded by the web fetch tool; the HTML version at ar5iv.labs.arxiv.org could.

## Done

The axiom system, in `PhyslibFrontier/Relativity/Causality/CausalLanguage/`. Its names are in the
namespace `FirstOrder.Language`, following Mathlib's `Language.order` and `partialOrderTheory`:

- `Basic.lean`: `Language.causal`, with one primitive statement (`q` is in the causal future of
  `p`), and isomorphisms `M ≃[Language.causal] N`, which preserve all formulas.
- `FutureLightCone.lean`, `ChronologicalFuture.lean`: both are *defined* from the causal order, with
  a formula (`futureLightConeFormula`, `chronologicalFutureFormula`) and a `realize_...` lemma.
- `CausalTheory.lean`: five axioms (`causal.Axiom`, `causalTheory`) and what follows in every model:
  the laws of a Kronheimer-Penrose causal space, and that each of the three relations determines
  the others.
- `CausalStructure.lean`: `SpaceTime (d + 1) ⊨ causalTheory`, and the defined light cone is
  Physlib's. False for `SpaceTime 0` (no light signals), hence `d + 1`. Translations and Physlib's
  orthochronous `LorentzGroup` preserve every formula.

Supporting results about Physlib's own definitions, in `PhyslibFrontier/Relativity/`:

- `Causality/FutureLightConeBoundary.lean`, `Causality/InteriorFutureLightCone.lean`,
  `Causality/CausallyFollows.lean`: the three relations as `‖Δx‖ = Δt`, `<` and `≤`. Use these three
  lemmas first; most proofs are then short. The first two files also have the characterization by
  the Minkowski product (`mem_..._iff`).
- `Causality/CausallyRelated.lean`: the light cone in terms of the causal order alone.
- `Tensors/RealTensor/Vector/Basic.lean`: `timeComponent` and `spatialPart` of sums, `ofTimeSpace`.

## Next: proved, but split off to keep the first change small

These files build and are in patch set 2 of change 94 on Gerrit. They should come back as a change
of their own, on top of this one:

- `CausalLanguage/CausalAutomorphism.lean`: `causalAutomorphism` (`p ↦ c • Λ • p + a`), and every
  *affine* causal automorphism is one (the affine case of Alexandrov-Zeeman). Support:
  `smul_basis_add_smul_mem_futureLightConeBoundary` and the two lemmas after it for
  `Causality/FutureLightConeBoundary.lean`, and `Tensors/RealTensor/Vector/MinkowskiProduct.lean`.
- `CausalLanguage/PrincipleOfRelativity.lean`: no formula distinguishes two events or two inertial
  observers, and proper time is not expressible. Support: `Special/ProperTime.lean`.

In both, use `mem_interiorFutureLightCone_iff` instead of unfolding `interiorFutureLightCone` or
projecting with `h.1`, `h.2`. They also use the old names `causalLanguage` and `CausalAxiom`: these
are now `FirstOrder.Language.causal` and `FirstOrder.Language.causal.Axiom`.

## Not done yet

- The full Alexandrov-Zeeman theorem (Giulini, Theorem 4): for `d ≥ 2` every causal automorphism is
  affine. A start: `causallyRelated_of_mem_futureLightConeBoundary` and
  `timeComponent_smul_spatialPart_of_mem_futureLightConeBoundary` show that the events between the
  ends of a light signal lie on a straight path.
- The version for double cones, without time orientation (Giulini, Theorem 5).
- Section 3 of Giulini as an axiom system of its own: homogeneity, isotropy and boosts give the
  Lorentz or the Galilei group. It needs sentences about velocities and real numbers, so a language
  with a second kind of object (numbers), as in the first-order axioms of Andréka, Madarász and
  Németi. Connect it to `LorentzGroup.boost` and Physlib's `GalileanGroup`.
- `causalTheory` does not single out Minkowski spacetime. Axioms for the dimension, and for inertial
  observers and clocks, are missing.
- A `Group` instance on `SpaceTime d ≃[Language.causal] SpaceTime d` (Mathlib has `refl`, `symm` and
  `comp` only), and the map from the orthochronous Poincaré group. Physlib itself has no Poincaré
  group; the one in PhyslibAlpha may not be imported.
- Existing results not yet derived from axioms: `SpaceTime.properTime`, the twin paradox, time
  dilation and length contraction.

## Review notes

- One definition per file, so each notion defined in the language has its own file.
- A lemma goes in the file of the most downstream definition in its statement, also for Physlib's
  own definitions: `interiorFutureLightCone` and `futureLightConeBoundary` come before
  `causallyFollows`, which comes before `causallyRelated`.
- Every definition gets a `mem_..._iff` lemma, and proofs use it instead of unfolding.
- Put a new language or theory in the `FirstOrder.Language` namespace, never in the root namespace.
- Foundations first, applications in a later change.
- Use Mathlib's `Relations.reflexive` etc. for standard axioms.
