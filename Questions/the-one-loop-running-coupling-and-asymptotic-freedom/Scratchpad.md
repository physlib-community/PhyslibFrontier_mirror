# Scratchpad

## Done

The library solves the one-loop equation, in `PhyslibFrontier/Particles/OneLoopRunning/`:

- `Basic.lean`: the structure `OneLoopRunning` (`b₀`, `μ₀`, `g₀`), `betaFunction` and its closed
  form `betaFunction_apply`.
- `InverseSquaredCoupling.lean`: `inverseSquaredCoupling`, its derivative, that the scales where it
  is positive form an interval, and its limit as `μ → ∞` for `b₀ > 0`.
- `RunningCoupling.lean`: `runningCoupling`, its derivative, its limit zero as `μ → ∞` for `b₀ > 0`,
  and `runningCoupling_eq_of_one_div_sq_eq`.
- `IsSolutionOn.lean`: `IsSolutionOn`, existence, uniqueness, the formula for `1/g²`, and
  `IsSolutionOn.tendsto_atTop_zero` (any solution tends to zero as `μ → ∞` for `b₀ > 0`).
- `LandauPole.lean`: `landauPole`, that for `b₀ > 0` the solution exists exactly above it
  (`isSolutionOn_runningCoupling_Ioi`, `IsSolutionOn.landauPole_lt`), and that any solution diverges
  there (`IsSolutionOn.tendsto_nhdsGT_landauPole_atTop`).

The uniqueness step is `eq_zero_of_hasDerivAt_smul_self`, in
`PhyslibFrontier/Mathematics/ForMathlib/ODE/Gronwall.lean`.

`Evidence/Basic.md` describes these. There is no `Challenge.lean` or `Solution.lean` yet.

## Next steps

1. Asymptotic freedom and `SU(N)`.
   - In `Basic.lean`: for `g > 0`, `betaFunction g < 0 ↔ 0 < b₀`.
   - Define asymptotic freedom as: a solution exists on `Ici μ₀` and tends to zero. Show it holds
     exactly when `b₀ > 0`. Do not define it by the limit of `runningCoupling` alone. For `b₀ < 0`
     Lean gives `1 / √(negative) = 0`, so that limit is zero for no physical reason.
   - A structure for quantum chromodynamics with `N` colours and `n_f` flavours, with
     `b₀ = 11N/3 - 2n_f/3`. Show `b₀ > 0 ↔ n_f < 11N/2`, and for `N = 3` that this is `n_f ≤ 16`.
2. `Challenge.lean` and `Solution.lean`. State the results for any solution `IsSolutionOn g I`, not
   only for `runningCoupling`, and include existence. Then update `Basic.md` and write `Status`.

## Notes

- The limits for a general solution on `I` assume `I ∈ atTop` or `I ∈ 𝓝[>] landauPole`. For
  `I = Ioi landauPole` these are `Ioi_mem_atTop _` and `self_mem_nhdsWithin`.
- For `b₀ < 0` the same formula gives a pole above `μ₀`, as in quantum electrodynamics. The question
  does not ask for it, and the library only treats the limits for `b₀ > 0`.
- Dividing the equation by `g³` needs `g ≠ 0`, which is not known at the start. The proof avoids
  this. The function `h = g² * inverseSquaredCoupling` obeys the linear equation
  `h' = (b₀ g² / (8π² μ)) (1 - h)` with `h(μ₀) = 1`. So `h - 1` obeys
  `f' = w f` and vanishes at `μ₀`, hence everywhere.
- `docs/references.bib` is not in the list of files this task may change, and it has no entry for
  the question's own reference (Gross and Wilczek 1973). The files cite Peskin and Schroeder.
