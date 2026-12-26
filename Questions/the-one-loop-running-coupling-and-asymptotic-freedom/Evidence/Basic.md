# Evidence: the one-loop running coupling

The question is stated in Lean in `Evidence/Challenge.lean`, as ten lemmas in the namespace
`AsymptoticFreedom`. Each is proved in `Evidence/Solution.lean` from results of the library, in
`PhyslibFrontier/Particles/OneLoopRunning/` and `PhyslibFrontier/Particles/QuantumChromodynamics/`.

## The definitions the challenge uses

| Lean | Physics |
| --- | --- |
| `OneLoopRunning` | the data `b₀`, `μ₀ > 0` and `g₀ > 0`; the coefficient `b₀` is any real number |
| `OneLoopRunning.betaFunction` | `β(g) = -b₀ g³ / (16π²)` |
| `OneLoopRunning.IsSolutionOn` | a function `g` is a solution on an interval `I` of scales |
| `OneLoopRunning.IsAsymptoticallyFree` | a solution exists at all `μ ≥ μ₀` and `g(μ) → 0` as `μ → ∞` |
| `QuantumChromodynamics` | the gauge group `SU(N)`, `N ≥ 2`, with `n_f` quark flavours |

`R.IsSolutionOn g I` means the following. The set `I` is an interval of positive scales and
contains `μ₀`. The function `g` is differentiable at every scale in `I`. It satisfies
`μ dg/dμ = -b₀ g³ / (16π²)` at every `μ` in `I`, and `g(μ₀) = g₀`.

`R.IsAsymptoticallyFree` means that there is a function `g` with `R.IsSolutionOn g I` for `I` the
set of all `μ ≥ μ₀`, and with `g(μ) → 0` as `μ → ∞`.

## The question in Lean

Write `Λ = μ₀ exp(-8π² / (b₀ g₀²))`. The challenge writes out `Λ` and the right-hand side
`1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` in full, so it does not depend on the library's names for them.

For any sign of `b₀`:

- `exists_isSolutionOn`: there is a solution on the set of all `μ > 0` with
  `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀) > 0`.
- `apply_pos_and_one_div_sq_eq`: any solution `g` on any interval `I` satisfies, for every `μ` in
  `I`, `g(μ) > 0` and `1/g(μ)² = 1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`.

For `b₀ > 0`:

- `exists_isSolutionOn_Ioi`: there is a solution on the set of all `μ > Λ`.
- `lt_of_isSolutionOn`: every scale `μ` that a solution reaches satisfies `μ > Λ`.
- `tendsto_atTop_zero`: a solution whose interval contains all sufficiently large scales satisfies
  `g(μ) → 0` as `μ → ∞`.
- `tendsto_nhdsGT_atTop`: a solution whose interval contains all scales just above `Λ` satisfies
  `g(μ) → +∞` as `μ` decreases to `Λ`.

Asymptotic freedom and `SU(N)`, where the last three lemmas take any running `R` with
`b₀ = 11N/3 - 2n_f/3`:

- `isAsymptoticallyFree_iff`: the coupling is asymptotically free exactly when `b₀ > 0`.
- `oneLoopCoefficient_pos_iff`: `b₀ > 0` exactly when `n_f < 11N/2`.
- `isAsymptoticallyFree_iff_numberOfFlavors_lt`: the coupling is asymptotically free exactly when
  `n_f < 11N/2`.
- `isAsymptoticallyFree_iff_numberOfFlavors_le_sixteen`: for `N = 3`, it is asymptotically free
  exactly when `n_f ≤ 16`.

## Why this is the question

The equation, the initial condition `g(μ₀) = g₀ > 0` and the normalisation of `b₀` are those of the
question. The sign of `b₀` is not assumed except where the question assumes `b₀ > 0`.

The question asks for the formula wherever the right-hand side is positive. The first lemma gives a
solution on that whole region. The second shows that every solution satisfies the formula and is
positive, so `g(μ)` is fixed by the formula and the solution is unique. It is not assumed that `g`
is nonzero or positive away from `μ₀`. That is proved.

The two limits are shown for any solution. A limit at `Λ` or as `μ → ∞` only makes sense for a
solution that is defined near `Λ` or at all large scales, so each lemma assumes this. By
`exists_isSolutionOn_Ioi` both assumptions can be met at once, by a solution on all `μ > Λ`. The
limit at `Λ` is taken from above, because by `lt_of_isSolutionOn` no solution reaches `Λ` or any
scale below it. So `Λ` is the finite scale at which the coupling diverges.

The question calls a coupling asymptotically free when it tends to zero as `μ → ∞`. The definition
`IsAsymptoticallyFree` asks for this of a solution of the equation that exists at all scales above
`μ₀`, not of a formula. For `b₀ < 0` the right-hand side of the formula becomes negative at large
`μ`, and Lean gives `1/√x` the value zero for `x < 0`. The limit of the formula would then be zero,
although no solution exists there.

For `SU(N)` the value `b₀ = 11N/3 - 2n_f/3` is the one the question gives. The lemmas take it as a
hypothesis on the running `R`, with `N` and `n_f` from a `QuantumChromodynamics`. The question's
"`n_f < 11N/2`" is read as a statement about real numbers, and its "`N = 3` is asymptotically free
for `n_f ≤ 16`" as the equivalence for natural `n_f`. The structure asks for `N ≥ 2`, so that
`SU(N)` is a non-Abelian gauge group. The equivalences do not use this.

The scales are positive real numbers in a fixed unit of energy.

## The library results used

The solution puts together these results, under `OneLoopRunning` unless stated. In the library
`1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` is `inverseSquaredCoupling`, its inverse square root is
`runningCoupling`, and `Λ` is `landauPole`.

- `isSolutionOn_runningCoupling` and, for `b₀ > 0`, `isSolutionOn_runningCoupling_Ioi`: the running
  coupling is a solution on the region where the right-hand side is positive, which for `b₀ > 0` is
  the set of all `μ > Λ` (`inverseSquaredCoupling_pos_iff`).
- `IsSolutionOn.apply_pos` and `IsSolutionOn.one_div_sq_eq_inverseSquaredCoupling`: positivity and
  the formula for any solution. The uniqueness step is `eq_zero_of_hasDerivAt_smul_self`, in
  `PhyslibFrontier/Mathematics/ForMathlib/ODE/Gronwall.lean`.
- `IsSolutionOn.landauPole_lt`, `IsSolutionOn.tendsto_atTop_zero` and
  `IsSolutionOn.tendsto_nhdsGT_landauPole_atTop`: the results for `b₀ > 0`.
- `isAsymptoticallyFree_iff`. For `b₀ ≤ 0` its proof uses
  `IsSolutionOn.not_tendsto_atTop_zero`: since `g(μ) ≥ g₀` for every `μ ≥ μ₀`
  (`IsSolutionOn.referenceCoupling_le_apply`), no solution tends to zero.
- `QuantumChromodynamics.oneLoopCoefficient_pos_iff` and
  `QuantumChromodynamics.oneLoopCoefficient_pos_iff_of_numberOfColors_eq_three`: the arithmetic of
  `b₀ = 11N/3 - 2n_f/3`.

The library also has `QuantumChromodynamics.oneLoopRunning`, the running with this `b₀`, and
`QuantumChromodynamics.isAsymptoticallyFree_oneLoopRunning_iff` with its `N = 3` version.

## Not shown

- The coefficient `b₀ = 11N/3 - 2n_f/3` is taken as given, as in the question. Its derivation from
  the gluon, ghost and quark loops is not formalised.
- The one-loop equation is the starting point, as in the question. It is not derived from Feynman
  diagrams.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Section 12.3 (the evolution of a coupling with the energy scale), Section 16.5 (the one-loop
  beta function of a non-Abelian gauge theory), Section 16.7 (asymptotic freedom of quantum
  chromodynamics) and Section 17.2 (the one-loop running of the strong coupling)
  [ref: peskin_schroeder_qft].
