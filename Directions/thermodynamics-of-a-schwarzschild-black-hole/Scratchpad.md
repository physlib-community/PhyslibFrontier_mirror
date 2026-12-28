Done in Relativity/General/SchwarzschildConstants: classical constants and horizon area. SchwarzschildThermodynamicConstants extends these constants and proves quadratic entropy, the exact merger gain and strict entropy increase when the final mass is the sum of two positive masses.

The quadratic formula uses `entropy_def` and `SchwarzschildConstants.horizonArea_def`. Both merger results assume a Schwarzschild remnant.

Done: Entropy.lean proves the mass derivative of entropy. SchwarzschildConstants/Energy.lean and HawkingTemperature.lean give the energy derivative and temperature positivity. FirstLaw.lean establishes the first law for positive mass.

Done: EnergyOfTemperature/Basic.lean recovers rest energy from Hawking temperature and proves the temperature derivative. EnergyOfTemperature/HeatCapacity.lean proves the exact heat capacity and strict negativity for positive mass. No steps remain.

The reference note states the rest energy relation in words and uses Townsend, problem 5, for the temperature input. Wald, page 27, footnote 10 discusses the negative heat capacity.
