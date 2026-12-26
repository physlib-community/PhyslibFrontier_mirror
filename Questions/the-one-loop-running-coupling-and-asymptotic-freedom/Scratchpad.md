# Scratchpad

## Done

The library solves the one-loop equation, in `PhyslibFrontier/Particles/OneLoopRunning/`:

- `Basic.lean`: the structure `OneLoopRunning` (`b₀`, `μ₀`, `g₀`), `betaFunction`, its closed
  form `betaFunction_apply`, and `betaFunction_neg_iff` (for `g > 0`, `β(g) < 0 ↔ b₀ > 0`).
- `InverseSquaredCoupling.lean`: `inverseSquaredCoupling`, its derivative, that the scales where it
  is positive form an interval, its limit as `μ → ∞` for `b₀ > 0`, and above `μ₀` the bounds
  `le_inverseSquaredCoupling_of_oneLoopCoefficient_nonneg` (`≥ 1/g₀²` for `b₀ ≥ 0`) and
  `inverseSquaredCoupling_le_of_oneLoopCoefficient_nonpos` (`≤ 1/g₀²` for `b₀ ≤ 0`).
- `RunningCoupling.lean`: `runningCoupling`, its derivative, its limit zero as `μ → ∞` for `b₀ > 0`,
  and `runningCoupling_eq_of_one_div_sq_eq`.
- `IsSolutionOn.lean`: `IsSolutionOn`, `IsSolutionOn.mono`, existence (also
  `isSolutionOn_runningCoupling_Ici`: for `b₀ > 0` a solution on `Ici μ₀`), uniqueness, the
  formula for `1/g²`, `IsSolutionOn.tendsto_atTop_zero` (`b₀ > 0`), and for `b₀ ≤ 0`
  `IsSolutionOn.referenceCoupling_le_apply` and `IsSolutionOn.not_tendsto_atTop_zero`.
- `LandauPole.lean`: `landauPole`, that for `b₀ > 0` the solution exists exactly above it
  (`isSolutionOn_runningCoupling_Ioi`, `IsSolutionOn.landauPole_lt`), and that any solution diverges
  there (`IsSolutionOn.tendsto_nhdsGT_landauPole_atTop`).
- `IsAsymptoticallyFree.lean`: `IsAsymptoticallyFree` (a solution on `Ici μ₀` that tends to zero),
  `isAsymptoticallyFree_iff` (`↔ 0 < b₀`) and
  `isAsymptoticallyFree_iff_betaFunction_neg`.

And in `PhyslibFrontier/Particles/QuantumChromodynamics/`:

- `Basic.lean`: the structure `QuantumChromodynamics` (`numberOfColors ≥ 2`, `numberOfFlavors`),
  `oneLoopCoefficient = 11N/3 - 2n_f/3`, `oneLoopCoefficient_pos_iff` (`↔ n_f < 11N/2`, in `ℝ`) and
  `oneLoopCoefficient_pos_iff_of_numberOfColors_eq_three` (`↔ n_f ≤ 16`).
- `OneLoopRunning.lean`: `oneLoopRunning Q μ₀ g₀ hμ₀ hg₀ : OneLoopRunning`,
  `isAsymptoticallyFree_oneLoopRunning_iff` and its `N = 3` version.

The uniqueness step is `eq_zero_of_hasDerivAt_smul_self`, in
`PhyslibFrontier/Mathematics/ForMathlib/ODE/Gronwall.lean`.

`Evidence/Basic.md` describes all of these. There is no `Challenge.lean` or `Solution.lean` yet.

## Next steps

1. `Challenge.lean` and `Solution.lean`, gathering the library results. State them for any solution
   `IsSolutionOn g I`, not only for `runningCoupling`, and include existence:
   - existence on `{μ | 0 < μ ∧ 0 < inverseSquaredCoupling μ}` and the formula for any solution;
   - for `b₀ > 0`: `g → 0` at `atTop` (for `I ∈ atTop`), and `g → ∞` at `𝓝[>] landauPole` (for
     `I ∈ 𝓝[>] landauPole`), with `landauPole` unfolded or named;
   - `isAsymptoticallyFree_iff`, and the two `QuantumChromodynamics` equivalences.
   Then update `Basic.md` to name the challenge, and write `Status` once the challenge covers every
   part of the question.

## Notes

- The limits for a general solution on `I` assume `I ∈ atTop` or `I ∈ 𝓝[>] landauPole`. For
  `I = Ioi landauPole` these are `Ioi_mem_atTop _` and `self_mem_nhdsWithin`.
- Do not define asymptotic freedom by the limit of `runningCoupling` alone. For `b₀ < 0` Lean gives
  `1 / √(negative) = 0`, so that limit is zero for no physical reason.
- For `b₀ ≤ 0` the proof that no solution tends to zero needs no Landau pole: `1/g² ≤ 1/g₀²` above
  `μ₀` gives `g ≥ g₀`.
- Dividing the equation by `g³` needs `g ≠ 0`, which is not known at the start. The proof avoids
  this. The function `h = g² * inverseSquaredCoupling` obeys the linear equation
  `h' = (b₀ g² / (8π² μ)) (1 - h)` with `h(μ₀) = 1`. So `h - 1` obeys
  `f' = w f` and vanishes at `μ₀`, hence everywhere.
- `docs/references.bib` is not in the list of files this task may change, and it has no entry for
  the question's own reference (Gross and Wilczek 1973). The files cite Peskin and Schroeder.
- The value `b₀ = 11N/3 - 2n_f/3` is a definition, taken from the question; it is not derived from
  loop diagrams.
