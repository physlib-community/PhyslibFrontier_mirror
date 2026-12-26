# Scratchpad

## Done

The library solves the one-loop equation, in `PhyslibFrontier/Particles/OneLoopRunning/`:

- `Basic.lean`: the structure `OneLoopRunning` (`b₀`, `μ₀`, `g₀`), `betaFunction` and its closed
  form `betaFunction_apply`.
- `InverseSquaredCoupling.lean`: `inverseSquaredCoupling`, its derivative and where it is positive.
- `RunningCoupling.lean`: `runningCoupling`, its derivative, and
  `runningCoupling_eq_of_one_div_sq_eq`.
- `IsSolutionOn.lean`: `IsSolutionOn`, existence, uniqueness and the formula for `1/g²`.

The uniqueness step is `eq_zero_of_hasDerivAt_smul_self`, in
`PhyslibFrontier/Mathematics/ForMathlib/ODE/Gronwall.lean`.

`Evidence/Basic.md` describes these. There is no `Challenge.lean` or `Solution.lean` yet.

## Next steps

1. `OneLoopRunning/LandauPole.lean`, about 170 lines. A draft of all of this compiled, and was
   left out only to keep the first change within the size limit.
   - `landauPole := μ₀ * exp (-(8 * π ^ 2) / (b₀ * g₀ ^ 2))`. It is positive, and below `μ₀` for
     `b₀ > 0`.
   - `inverseSquaredCoupling μ = b₀ / (8 * π ^ 2) * log (μ / landauPole)` for `b₀ ≠ 0`, `μ > 0`.
     Rewrite with `← div_div μ`, `log_div`, `log_exp`, then `field_simp; ring`. So for `b₀ > 0` it
     is positive exactly above the pole, and `runningCoupling` is a solution on `Ioi landauPole`.
   - For `b₀ > 0`, `runningCoupling` tends to `0` along `atTop`: use `tendsto_log_atTop`,
     `tendsto_sqrt_atTop` and `Tendsto.const_div_atTop`.
   - For `b₀ > 0`, `runningCoupling` tends to `atTop` along `𝓝[>] landauPole`: use
     `tendsto_inv_nhdsGT_zero`.
   - Carry both limits over to any solution with `IsSolutionOn.eq_runningCoupling` and
     `Tendsto.congr'`.
2. Asymptotic freedom and `SU(N)`.
   - In `Basic.lean`: for `g > 0`, `betaFunction g < 0 ↔ 0 < b₀`.
   - Define asymptotic freedom as: a solution exists on `Ici μ₀` and tends to zero. Show it holds
     exactly when `b₀ > 0`. Do not define it by the limit of `runningCoupling` alone. For `b₀ < 0`
     Lean gives `1 / √(negative) = 0`, so that limit is zero for no physical reason.
   - A structure for quantum chromodynamics with `N` colours and `n_f` flavours, with
     `b₀ = 11N/3 - 2n_f/3`. Show `b₀ > 0 ↔ n_f < 11N/2`, and for `N = 3` that this is `n_f ≤ 16`.
3. `Challenge.lean` and `Solution.lean`. State the results for any solution `IsSolutionOn g I`, not
   only for `runningCoupling`, and include existence. Then update `Basic.md` and write `Status`.

## Notes

- Dividing the equation by `g³` needs `g ≠ 0`, which is not known at the start. The proof avoids
  this. The function `h = g² * inverseSquaredCoupling` obeys the linear equation
  `h' = (b₀ g² / (8π² μ)) (1 - h)` with `h(μ₀) = 1`. So `h - 1` obeys
  `f' = w f` and vanishes at `μ₀`, hence everywhere.
- `docs/references.bib` is not in the list of files this task may change, and it has no entry for
  the question's own reference (Gross and Wilczek 1973). The files cite Peskin and Schroeder.
