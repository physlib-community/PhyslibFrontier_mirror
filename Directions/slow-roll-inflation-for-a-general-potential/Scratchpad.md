# Slow-roll inflation for a general potential

The direction is finished. Everything it asks for is in
`PhyslibFrontier/Cosmology/SingleFieldInflation/`:

- `ε`, `η`, `N`, `n_s` and `r` for a general potential: `SlowRollEpsilon.lean`, `SlowRollEta.lean`,
  `NumberOfEFolds.lean`, `SpectralIndex.lean`, `TensorToScalarRatio.lean`.
- The end of inflation `ε = 1`: `IsEndOfInflation.lean`.
- The target `V = c φ^p`, with `ε`, `η`, `n_s` and `r` in terms of `N`: `Monomial.lean`, for real
  `p > 0` and positive field values.
- `Quadratic.lean` also covers zero and negative field values, and `quadratic_eq_monomial` shows it
  is the case `p = 2`.
