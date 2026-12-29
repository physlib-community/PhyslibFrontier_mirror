# Scratchpad: Emergent sound cone of the harmonic chain

## Done

- `PhyslibFrontier/CondensedMatter/LatticeModels/HarmonicChain/`:
  - `Basic.lean`: the `HarmonicChain` structure with positive mass, spring constant and spacing.
  - `Force.lean`: the net spring force `force`.
  - `EquationOfMotion.lean`: Newton's second law `EquationOfMotion`.
  - `Dispersion.lean`: `dispersion` and its nonnegativity and squared form.
  - `PlaneWave.lean`: `planeWave`, `planeWave_zero_zero`, and
    `equationOfMotion_planeWave_iff` on the nonnegative acoustic branch.
- No other harmonic-chain model was found in `PhyslibFrontier/`.

## Next

- Prove small-`k` linearity `ω(k) / |k| → c` with `c = spacing * √(springConstant / mass)`.
- Prove the bound `|deriv dispersion k| ≤ c` for every wavenumber, using `deriv = 0` at the
  cusps where `sin(k spacing / 2) = 0`, and the group velocity formula away from those cusps.
