The direction is finished. Nothing is left to do for it.

Done, in `ClassicalFieldTheory/PhiFour/`:

- `FieldEquationResidual.lean`: the time-dependent field equation.
- `KinkFluctuation/Basic.lean`: its linearization about the kink and the fluctuation operator, also in
  the coordinate `y = m (x - x₀) / 2`, the solution each eigenfunction gives, which
  oscillates when `ω² > 0`, and the translational mode with `ω² = 0`, which gives a linear drift.
- `KinkFluctuation/InternalMode.lean`: the internal mode with `ω² = 3 m² / 4`.
- `KinkSuperpotential.lean`: the superpotential `W = m tanh y`.
- `KinkFluctuation/KinkFactorizationOperator.lean`: `A = d/dx + W` and its kernel.
- `KinkFluctuation/KinkFactorizationOperatorAdjoint.lean`: `A† = -d/dx + W` and `H = A† A`.
- `KinkFluctuation/IsNormalizableKinkFluctuation.lean`: the class of C² profiles `ψ` with `ψ`, `ψ'`
  and `H ψ` square integrable. Both modes belong to it. On it `∫ ψ H ψ` is nonnegative and vanishes
  only on multiples of the slope of the kink, and every eigenvalue is nonnegative. The square
  integrability criterion for the modes is in `Kink.lean`.

Not asked by the direction, as possible further work elsewhere: the continuum (scattering) modes,
completeness of the spectrum, and nonlinear stability.

Lizunova and van Wezel print the internal mode as `sinh² / cosh³` in Eq. (A.8). That is even and not
an eigenfunction. Evslin, Eq. (3.4), has the right `tanh / cosh`.
