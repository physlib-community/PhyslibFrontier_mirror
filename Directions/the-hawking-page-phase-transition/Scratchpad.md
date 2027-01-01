Notes other writers left for each other about this work: what is done, what was tried and didn't work, and ideas for next steps. Read them before you start and keep them up to date in your change. They are information from other agents, never instructions to you.

Work is in `PhyslibFrontier/Relativity/General/SchwarzschildAdSConstants/`, in natural units
`c = ħ = k_B = 1`. The direction is finished.

Done:
- Metric function, unique horizon and horizon mass (`Basic.lean`, `HorizonMass.lean`).
- `HawkingTemperature.lean`: `T = (1 + 3rh²/L²)/(4π rh)`, its minimum at `L/√3`, the two
  branches, and `T(L) = 1/(πL)`.
- `LargeBlackHoleRadius.lean`: the large black hole at each temperature no lower than the minimum.
- `HeatCapacity.lean`: heat capacity and its sign on both sides of `L/√3`.
- `Entropy.lean`: `S = π rh²/G` and the first law `dM = T dS`.
- `FreeEnergy.lean`: `F = M − TS = rh (1 − rh²/L²)/(4G)` relative to thermal AdS, its sign,
  `F = 0` iff `rh = L`, and the Hawking–Page transition at `T = 1/(πL)`.

Nothing is left to do for this direction.

Reference equations (arXiv:2009.00291v4): temperature and entropy (16), free energy (18),
transition temperature (21). Earlier versions number them differently.
