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

- `SoundSpeed.lean`: the long-wavelength phase speed limit, global frequency difference
  bound, opposite one-sided slopes at cusps, group velocity elsewhere and all-wavenumber
  derivative bound. The cone bounds group velocities, not strict support of disturbances.

  The sine determines the sign of the cosine prefactor in `hasDerivAt_dispersion`.

No remaining steps.
