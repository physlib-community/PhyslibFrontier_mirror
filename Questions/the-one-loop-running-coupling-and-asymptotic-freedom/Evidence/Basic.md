# Evidence: the one-loop running coupling

The Lean shows the first two parts of the question. It solves the one-loop renormalisation group
equation and gives the formula for `1/g(μ)²`. For `b₀ > 0` it shows that the coupling tends to zero
as `μ → ∞` and diverges at the scale `μ₀ exp(-8π² / (b₀ g₀²))`. The part about `SU(N)` is not shown
yet.

## Definitions

All declarations are in the library, in `PhyslibFrontier/Particles/OneLoopRunning/`.

| Lean | Physics |
| --- | --- |
| `OneLoopRunning` | the data `b₀`, `μ₀ > 0` and `g₀ > 0`; the coefficient `b₀` is any real number |
| `OneLoopRunning.betaFunction` | `β(g) = -b₀ g³ / (16π²)` |
| `OneLoopRunning.inverseSquaredCoupling` | `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`, the right-hand side in the question |
| `OneLoopRunning.runningCoupling` | the inverse square root of that right-hand side |
| `OneLoopRunning.landauPole` | the scale `Λ = μ₀ exp(-8π² / (b₀ g₀²))` |
| `OneLoopRunning.IsSolutionOn` | a function `g` is a solution on an interval `I` of scales |

`R.IsSolutionOn g I` means the following. The set `I` is an interval of positive scales and
contains `μ₀`. The function `g` is differentiable at every scale in `I`. It satisfies
`μ dg/dμ = -b₀ g³ / (16π²)` at every `μ` in `I`, and `g(μ₀) = g₀`.

## Results

**A solution exists wherever the right-hand side is positive.**
`OneLoopRunning.isSolutionOn_runningCoupling` shows that the running coupling is a solution on
the set of all scales `μ > 0` with `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀) > 0`. The lemma includes that
this set is an interval and contains `μ₀`.

**Every solution satisfies the formula.**
`OneLoopRunning.IsSolutionOn.one_div_sq_eq_inverseSquaredCoupling` shows that any solution `g` on
an interval `I` satisfies, for every `μ` in `I`,

`1/g(μ)² = 1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`.

**The solution is unique and stays positive.** On `I`, `OneLoopRunning.IsSolutionOn.apply_pos`
shows `g(μ) > 0`, and `OneLoopRunning.IsSolutionOn.eq_runningCoupling` shows that `g` equals the
running coupling. `OneLoopRunning.IsSolutionOn.inverseSquaredCoupling_pos` shows that the
right-hand side is positive at every `μ` in `I`.

The remaining results assume `b₀ > 0`.

**The solution exists at all scales above `Λ`, and only there.**
`OneLoopRunning.inverseSquaredCoupling_pos_iff` shows, for `μ > 0`, that the right-hand side of the
formula is positive exactly when `μ > Λ`. `OneLoopRunning.isSolutionOn_runningCoupling_Ioi` shows
that the running coupling is a solution on the set of all `μ > Λ`.
`OneLoopRunning.IsSolutionOn.landauPole_lt` shows that any solution on `I` has `μ > Λ` for every `μ`
in `I`. The scale `Λ` is positive (`OneLoopRunning.landauPole_pos`) and lies below `μ₀`
(`OneLoopRunning.landauPole_lt_referenceScale`).

**The coupling tends to zero at high energies.**
`OneLoopRunning.IsSolutionOn.tendsto_atTop_zero` shows that any solution `g` whose interval `I`
contains all sufficiently large scales satisfies `g(μ) → 0` as `μ → ∞`.

**The coupling diverges at `Λ`.**
`OneLoopRunning.IsSolutionOn.tendsto_nhdsGT_landauPole_atTop` shows that any solution `g` whose
interval `I` contains all scales just above `Λ` satisfies `g(μ) → +∞` as `μ` decreases to `Λ`.

## Why this captures these parts of the question

The equation, the initial condition and the normalisation of `b₀` are those of the question. The
sign of `b₀` is not assumed. The question asks for the formula wherever the right-hand side is
positive. The first result gives a solution on that whole region. The second shows that the
formula holds for any solution, not only for the one written down. It is not assumed that `g` is
nonzero or positive away from `μ₀`. That is proved.

The two limits are also shown for any solution. A limit at `Λ` or as `μ → ∞` only makes sense for a
solution that is defined near `Λ` or at all large scales, so each result assumes this. The
assumption can be met, since the running coupling is a solution at all scales above `Λ`. The limit
at `Λ` is taken from above, because no solution reaches `Λ` or any scale below it.

The scales are positive real numbers in a fixed unit of energy. The equation is the starting
point, as in the question. The Lean does not derive it from Feynman diagrams.

## Not shown yet

- For `SU(N)` with `n_f` quark flavours, `b₀ = 11N/3 - 2n_f/3` is positive exactly when
  `n_f < 11N/2`, and quantum chromodynamics is asymptotically free for `n_f ≤ 16`.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Section 12.3 (the evolution of a coupling with the energy scale), Section 16.5 (the one-loop
  beta function of a non-Abelian gauge theory) and Section 17.2 (the one-loop running of the
  strong coupling) [ref: peskin_schroeder_qft].
