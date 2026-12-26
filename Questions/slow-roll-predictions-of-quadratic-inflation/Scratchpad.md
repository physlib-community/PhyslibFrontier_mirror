# Scratchpad: slow-roll predictions of quadratic inflation

## Done

In `PhyslibFrontier/Cosmology/SingleFieldInflation/`:

- `Basic.lean`: the structure `SingleFieldInflation` (potential and reduced Planck mass).
- `SlowRollEpsilon.lean`, `SlowRollEta.lean`: the slow-roll parameters.
- `IsEndOfInflation.lean`: the end of inflation, `ε = 1`.
- `NumberOfEFolds.lean`: `numberOfEFolds φEnd φ = ∫ V / (M² V') dφ`, and when it is not negative.
- `Quadratic.lean`: the model `quadratic m M hM`, `ε = η = 2M²/φ²`, the end of inflation at
  `φ = ±√2 M`, and `N = φ²/(4M²) - 1/2`.

`Evidence/Basic.md` describes these. There is no `Challenge.lean`: the library's lemmas state the
question's claims directly.

The evidence now separates the nonzero-field condition for the strict inequality from the
unrestricted parameter identities and integral. For physical interpretation, take the branch
with `φ` and `φ_end` of the same sign and `|φ| ≥ √2 M`. The integral alone does not establish
an inflationary trajectory.

## Next step, which finishes the question

One small change. It was left out to keep the first change within about 500 lines.

1. `SpectralIndex.lean`: `spectralIndex φ = 1 - 6 * slowRollEpsilon φ + 2 * slowRollEta φ`, with
   `n_s = 1 - 3r/8 + 2η` as a general lemma.
2. `TensorToScalarRatio.lean`: `tensorToScalarRatio φ = 16 * slowRollEpsilon φ`, with `0 ≤ r`.
3. In `Quadratic.lean`, for `IsEndOfInflation φEnd` and `N = numberOfEFolds φEnd φ`: first
   `ε = 1/(2N + 1)`, then `n_s = 1 - 4/(2N + 1)` and `r = 16/(2N + 1)`. For `ε`, rewrite with
   `slowRollEpsilon_quadratic`, `IsEndOfInflation.numberOfEFolds_quadratic` and
   `← one_div_div (φ ^ 2)`, then `congr 1; ring`. This proof worked. The rest is `ring`, since
   `η = ε`. Name the lemma so that it differs from `slowRollEpsilon_quadratic`, for example
   `slowRollEpsilon_quadratic_eq_numberOfEFolds`.
4. Describe them in `Evidence/Basic.md`, remove them from its "What is not shown", and write
   `finished` to `Status`.

## Notes

- The results for the quadratic potential need `m ≠ 0`, but not `φ ≠ 0`. At `φ = 0` both sides are
  zero, because Lean gives a quotient by zero the value zero.
- The declarations are in the namespace `Cosmology.SingleFieldInflation`, as Physlib's cosmology
  is in `Cosmology`. New files should use it too.
- Baumann's lectures are `baumann_2009_tasi` in `docs/references.bib`, and every file cites the
  sections and equations it uses. New files should cite it the same way: section 13 has `r`
  (equation 225), `n_s` (equation 232) and the potential slow-roll parameters (equation 234).
- `Quadratic.lean` has `deriv_deriv_potential_quadratic` (`V'' = m²`) and
  `isEndOfInflation_quadratic_iff_sq` (`φ_end² = 2M²`) for the proofs of the next step.
- The lectures use the Hubble slow-roll parameters in their formula for `n_s` (equation 232,
  `n_s - 1 = 2η - 4ε`). The question uses the potential slow-roll parameters, for which
  `n_s - 1 = 2η - 6ε`.
- Each definition has its own file, as the Code handbook's Organization page asks.
- Each definition has a lemma giving its formula: `slowRollEpsilon_eq`, `slowRollEta_eq`,
  `isEndOfInflation_iff` and `numberOfEFolds_eq_integral`. Rewrite with these in proofs instead of
  unfolding the definitions, as the Proofs page asks. The new definitions need such lemmas too.
- A possible extra: for `V, V' > 0`, `N` is the integral of `1 / (M √(2ε))`.
