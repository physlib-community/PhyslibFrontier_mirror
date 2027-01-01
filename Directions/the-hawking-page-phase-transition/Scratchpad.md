Work is in `PhyslibFrontier/Relativity/General/SchwarzschildAdSConstants/`, in natural units
`c = ħ = k_B = 1`.

Done: metric function and horizon mass, Hawking temperature `f'(rh)/(4π)` and its minimum at
`L/√3`, the sign of `dT/drh` on each side of `L/√3` (`deriv_hawkingTemperature_neg_iff`,
`_pos_iff`, `_eq_zero_iff`), monotonicity on both branches, heat capacity `(dM/drh)/(dT/drh)` and
its sign on both sides. Keep lemmas stated in physical quantities, not as raw algebra in `rh`, `L`.

Next step, which finishes the direction:
- `HawkingTemperature.lean`: `T(L) = 1/(πL)`, and `L` lies on the large branch `Ici (L/√3)`.
- `Entropy.lean`: `S = π rh²/G` and the first law `dM = T dS`.
- `FreeEnergy.lean`: `F = M − TS = rh (1 − rh²/L²)/(4G)` relative to thermal AdS (energy and free
  energy zero), its sign, `F = 0` iff `rh = L`, `F > 0` for every black hole with `T < 1/(πL)`,
  and for each `T > 1/(πL)` a black hole with `F < 0`, at
  `rh = L (2πLT + √(4π²L²T² − 3))/3`.
- Then write `finished` to `Status`.

Reference equations (arXiv:2009.00291v4): temperature and entropy (16), free energy (18),
transition temperature (21). Earlier versions number them differently.
