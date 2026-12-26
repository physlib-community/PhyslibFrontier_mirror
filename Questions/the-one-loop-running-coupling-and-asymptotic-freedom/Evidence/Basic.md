# Evidence: the one-loop running coupling

The Lean in the library covers each part of the question. It solves the one-loop renormalisation
group equation and gives the formula for `1/g(μ)²`. For `b₀ > 0` it shows that the coupling tends
to zero as `μ → ∞` and diverges at the scale `μ₀ exp(-8π² / (b₀ g₀²))`. It shows that the coupling
is asymptotically free exactly when `b₀ > 0`. For `SU(N)` with `n_f` quark flavours it shows that
this happens exactly when `n_f < 11N/2`, and for `N = 3` exactly when `n_f ≤ 16`.

## Definitions

The declarations are in the library, in `PhyslibFrontier/Particles/OneLoopRunning/` and
`PhyslibFrontier/Particles/QuantumChromodynamics/`.

| Lean | Physics |
| --- | --- |
| `OneLoopRunning` | the data `b₀`, `μ₀ > 0` and `g₀ > 0`; the coefficient `b₀` is any real number |
| `OneLoopRunning.betaFunction` | `β(g) = -b₀ g³ / (16π²)` |
| `OneLoopRunning.inverseSquaredCoupling` | `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`, the right-hand side in the question |
| `OneLoopRunning.runningCoupling` | the inverse square root of that right-hand side |
| `OneLoopRunning.landauPole` | the scale `Λ = μ₀ exp(-8π² / (b₀ g₀²))` |
| `OneLoopRunning.IsSolutionOn` | a function `g` is a solution on an interval `I` of scales |
| `OneLoopRunning.IsAsymptoticallyFree` | a solution exists at all `μ ≥ μ₀` and `g(μ) → 0` as `μ → ∞` |
| `QuantumChromodynamics` | the gauge group `SU(N)`, `N ≥ 2`, with `n_f` quark flavours |
| `QuantumChromodynamics.oneLoopCoefficient` | `b₀ = 11N/3 - 2n_f/3` |
| `QuantumChromodynamics.oneLoopRunning` | the running with this `b₀` and given `μ₀ > 0`, `g₀ > 0` |

`R.IsSolutionOn g I` means the following. The set `I` is an interval of positive scales and
contains `μ₀`. The function `g` is differentiable at every scale in `I`. It satisfies
`μ dg/dμ = -b₀ g³ / (16π²)` at every `μ` in `I`, and `g(μ₀) = g₀`.

`R.IsAsymptoticallyFree` means that there is a function `g` with `R.IsSolutionOn g I` for `I` the
set of all `μ ≥ μ₀`, and with `g(μ) → 0` as `μ → ∞`.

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

The next results hold for any sign of `b₀`.

**Asymptotic freedom holds exactly when `b₀ > 0`.**
`OneLoopRunning.isAsymptoticallyFree_iff` shows `R.IsAsymptoticallyFree ↔ b₀ > 0`.
For `b₀ ≤ 0`, `OneLoopRunning.IsSolutionOn.referenceCoupling_le_apply` shows `g(μ) ≥ g₀` for every
`μ ≥ μ₀` in `I`, so by `OneLoopRunning.IsSolutionOn.not_tendsto_atTop_zero` no solution tends to
zero. `OneLoopRunning.betaFunction_neg_iff` shows that `β(g) < 0` for `g > 0` exactly when `b₀ > 0`,
and `OneLoopRunning.isAsymptoticallyFree_iff_betaFunction_neg` restates asymptotic freedom as
`β(g₀) < 0`.

**`SU(N)` with `n_f` flavours.**
`QuantumChromodynamics.oneLoopCoefficient_pos_iff` shows `11N/3 - 2n_f/3 > 0 ↔ n_f < 11N/2`.
`QuantumChromodynamics.oneLoopCoefficient_pos_iff_of_numberOfColors_eq_three` shows, for `N = 3`,
`b₀ > 0 ↔ n_f ≤ 16`. For the running with this `b₀`, any `μ₀ > 0` and any `g₀ > 0`,
`QuantumChromodynamics.isAsymptoticallyFree_oneLoopRunning_iff` shows that it is asymptotically
free exactly when `n_f < 11N/2`. For `N = 3`,
`QuantumChromodynamics.isAsymptoticallyFree_oneLoopRunning_iff_of_numberOfColors_eq_three` shows
that it is asymptotically free exactly when `n_f ≤ 16`.

## Why this captures the question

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

The question calls a coupling asymptotically free when it tends to zero as `μ → ∞`. The definition
`IsAsymptoticallyFree` asks for this of a solution of the equation that exists at all scales above
`μ₀`. It does not use the formula `runningCoupling` alone. For `b₀ < 0` the right-hand side of the
formula becomes negative at large `μ`, and Lean gives `1/√x` the value zero for `x < 0`. The limit
of the formula would then be zero, although no solution exists there.

For `SU(N)` the value `b₀ = 11N/3 - 2n_f/3` is the one the question gives. It is the definition of
`QuantumChromodynamics.oneLoopCoefficient`, not computed from loop diagrams. The question's
"`n_f < 11N/2`" is read as a statement about real numbers, and its "`N = 3` is asymptotically free
for `n_f ≤ 16`" as the equivalence for natural `n_f`. The structure asks for `N ≥ 2`, so that
`SU(N)` is a non-Abelian gauge group. The equivalences do not use this.

## Not shown

- The coefficient `b₀ = 11N/3 - 2n_f/3` is taken as given. Its derivation from the gluon, ghost
  and quark loops is not formalised.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Section 12.3 (the evolution of a coupling with the energy scale), Section 16.5 (the one-loop
  beta function of a non-Abelian gauge theory), Section 16.7 (asymptotic freedom of quantum
  chromodynamics) and Section 17.2 (the one-loop running of the strong coupling)
  [ref: peskin_schroeder_qft].
