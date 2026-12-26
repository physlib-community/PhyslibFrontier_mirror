# Scratchpad: flat rotation curves in the deep-MOND limit

## Done

The library gives the whole answer, and `Evidence/Basic.md` names the declarations. The files are
in `PhyslibFrontier/Cosmology/ModifiedNewtonianDynamics/`.

- `Basic.lean`: the structure, Milgrom's law for vectors and real numbers, the Newtonian and
  deep-MOND regimes, the Newtonian acceleration.
- `CircularOrbit.lean`: `IsCircularOrbit`, the centripetal acceleration, `v² = G M / r` for
  `μ = 1`, `v⁴ = G M a₀` in the deep-MOND regime, and equal speeds at all radii.
- `SimpleInterpolatingFunction.lean`: `μ(x) = x / (1 + x)` and its unique positive solution.
- `Status` is `finished`: each of the question's three claims is a lemma of the library.

There is no `Challenge.lean` or `Solution.lean`. They would only repeat the library's lemmas.

## Notes

- `a = v² / r` is proved from `‖x(t)‖ = r` and Milgrom's law, not assumed.
- The velocity and acceleration are `∂ₜ x` and `∂ₜ (∂ₜ x)`, with no definitions of their own. So
  lemma names say `deriv`, not `velocity`.
- Write `Time.deriv_const` in full in files that open `Time`. The short name clashes with
  Mathlib's.
- The declarations are in the namespace `Cosmology.ModifiedNewtonianDynamics`, like the rest of
  Physlib's cosmology. Each definition has a lemma giving its formula (`milgromLaw_iff`,
  `isNewtonianRegime_iff`, `isDeepMONDRegime_iff`, `newtonianAcceleration_eq`,
  `simpleInterpolatingFunction_eq`). Rewrite with these in proofs instead of unfolding.
- The Lean files cite Famaey and McGaugh as `famaey_mcgaugh_2012` in `docs/references.bib`.

## Optional ideas, not asked by the question

- Existence: uniform motion on a circle of radius `r` at speed `v` is an `IsCircularOrbit` when
  `v² / r` solves Milgrom's law with `G M / r²`.
- The asymptotic form: if `μ(x) / x → 1` as `x → 0`, then `v⁴ → G M a₀` as `r → ∞`.
- The speed of a circular orbit at radius `r` for the simple interpolating function.
