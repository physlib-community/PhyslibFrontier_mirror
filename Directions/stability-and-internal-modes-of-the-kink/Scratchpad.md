Done, in `ClassicalFieldTheory/PhiFour/`:

- `FieldEquationResidual.lean`: the time-dependent field equation.
- `KinkFluctuation/Basic.lean`: its linearization about the kink and the fluctuation operator, also in
  the coordinate `y = m (x - x₀) / 2`, the solution each eigenfunction gives, which
  oscillates when `ω² > 0`, and the translational mode with `ω² = 0`, which gives a linear drift.
- `KinkFluctuation/InternalMode.lean`: the internal mode with `ω² = 3 m² / 4`.

Next step: linear stability. With `W = m tanh y` the operator is `(-d/dx + W) (d/dx + W)`, so on C²
functions that are square integrable with their first two derivatives the quadratic form is
`∫ (ψ' + W ψ)²`. It vanishes only on multiples of the slope of the kink. Both modes should be shown to
be such functions. That completes the direction.

Lizunova and van Wezel print the internal mode as `sinh² / cosh³` in Eq. (A.8). That is even and not
an eigenfunction. Evslin, Eq. (3.4), has the right `tanh / cosh`.
