# Scratchpad

## Done

The question is answered, and `Status` is `finished`.

- `Evidence/Challenge.lean` states the question as ten lemmas in the namespace `AsymptoticFreedom`,
  for any solution `IsSolutionOn g I`, with existence on the region where
  `1/g₀² + (b₀/(8π²)) ln(μ/μ₀) > 0` and, for `b₀ > 0`, on `Ioi Λ`. The right-hand side and
  `Λ = μ₀ exp(-8π²/(b₀ g₀²))` are written out in full. The `SU(N)` lemmas take any `R` with the
  hypothesis `R.oneLoopCoefficient = 11N/3 - 2n_f/3`, `N` and `n_f` from a `QuantumChromodynamics`.
- `Evidence/Solution.lean` proves each lemma in one or two lines from the library.
- `Evidence/Basic.md` describes the challenge and the library results it uses.

The library, in `PhyslibFrontier/Particles/OneLoopRunning/` (`Basic`, `InverseSquaredCoupling`,
`RunningCoupling`, `IsSolutionOn`, `LandauPole`, `IsAsymptoticallyFree`) and
`PhyslibFrontier/Particles/QuantumChromodynamics/` (`Basic`, `OneLoopRunning`), with the uniqueness
step `eq_zero_of_hasDerivAt_smul_self` in `PhyslibFrontier/Mathematics/ForMathlib/ODE/Gronwall.lean`.

## Possible improvements

- Derive `b₀ = 11N/3 - 2n_f/3` from the gluon, ghost and quark loops (far out of reach for now).

## Notes

- Do not define asymptotic freedom by the limit of `runningCoupling` alone. For `b₀ < 0` Lean gives
  `1 / √(negative) = 0`, so that limit is zero for no physical reason.
- Dividing the equation by `g³` needs `g ≠ 0`, which is not known at the start. The proof avoids
  this. The function `h = g² * inverseSquaredCoupling` obeys the linear equation
  `h' = (b₀ g² / (8π² μ)) (1 - h)` with `h(μ₀) = 1`. So `h - 1` obeys `f' = w f` and vanishes at
  `μ₀`, hence everywhere.
- `docs/references.bib` is not in the list of files the question task may change, and it has no
  entry for the question's own reference (Gross and Wilczek 1973,
  https://doi.org/10.1103/PhysRevLett.30.1343). The files cite Peskin and Schroeder; a change that
  may edit `docs/references.bib` could add Gross and Wilczek and cite it in `Basic.md`.
