# Scratchpad: slow-roll predictions of quadratic inflation

## Done

In `PhyslibFrontier/Cosmology/SingleFieldInflation/`:

- `Basic.lean`: the structure `SingleFieldInflation` (potential and reduced Planck mass).
- `SlowRollEpsilon.lean`, `SlowRollEta.lean`: the slow-roll parameters.
- `IsEndOfInflation.lean`: the end of inflation, `ε = 1`.
- `NumberOfEFolds.lean`: `numberOfEFolds φEnd φ = ∫ V / (M² V') dφ`, and when it is not negative.
- `TensorToScalarRatio.lean`: `r = 16ε`, when it is zero, and `0 ≤ r`.
- `SpectralIndex.lean`: `n_s = 1 - 6ε + 2η`, and `n_s = 1 - 3r/8 + 2η`.
- `Quadratic.lean`: the model `quadratic m M hM`, `ε = η = 2M²/φ²`, the end of inflation at
  `φ = ±√2 M`, `N = φ²/(4M²) - 1/2`, `ε = 1/(2N + 1)`, `n_s = 1 - 4/(2N + 1)`, `r = 16/(2N + 1)`
  and `n_s = 1 - r/4`.

`Evidence/Basic.md` describes these. There is no `Challenge.lean`: the library's lemmas state the
question's claims directly. `Status` is `finished`, because each claim of the question is a lemma of
the library.

The evidence separates the nonzero-field condition for the strict inequality from the unrestricted
parameter identities and integral. For physical interpretation, take the branch with `φ` and
`φ_end` of the same sign and `|φ| ≥ √2 M`. The integral alone does not establish an inflationary
trajectory.

## Next steps

None. The question is fully answered.

## Notes

- The results for the quadratic potential need `m ≠ 0`, but not `φ ≠ 0`. At `φ = 0` both sides
  still agree, because Lean gives a quotient by zero the value zero.
- The declarations are in the namespace `Cosmology.SingleFieldInflation`, as Physlib's cosmology
  is in `Cosmology`. New files should use it too.
- Baumann's lectures are `baumann_2009_tasi` in `docs/references.bib`, and every file cites the
  sections and equations it uses. Section 13 has `r` (equation 225), `n_s` (equation 232) and the
  relation between the Hubble and the potential slow-roll parameters (equation 234).
- Section 13.3 of the lectures is headed "Case Study: m²φ² Inflation". Its text could not be read
  with the tools available, which cut the HTML version off in section 13.2, so no file cites it.
- The lectures use the Hubble slow-roll parameters in their formula for `n_s` (equation 232,
  `n_s - 1 = 2η - 4ε`). The question uses the potential slow-roll parameters, for which
  `n_s - 1 = 2η - 6ε`. Equation 234 relates the two.
- Each definition has its own file, as the Code handbook's Organization page asks.
- Each definition has a lemma giving its formula: `slowRollEpsilon_eq`, `slowRollEta_eq`,
  `isEndOfInflation_iff` and `numberOfEFolds_eq_integral`. Rewrite with these in proofs instead of
  unfolding the definitions, as the Proofs page asks.
  For `n_s` and `r` they are `spectralIndex_eq` and `tensorToScalarRatio_eq`.
- An optional extra, not asked by the question: for `V, V' > 0`, `N` is the integral of
  `1 / (M √(2ε))`.
