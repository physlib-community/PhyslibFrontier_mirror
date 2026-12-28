Done in Relativity/General/SchwarzschildConstants: classical constants and horizon area. SchwarzschildThermodynamicConstants extends these constants and proves quadratic entropy, the exact merger gain and strict entropy increase when the final mass is the sum of two positive masses.

The quadratic formula uses `entropy_def` and `SchwarzschildConstants.horizonArea_def`. Both merger results assume a Schwarzschild remnant.

Done: Entropy.lean proves the mass derivative of entropy. SchwarzschildConstants/Energy.lean and HawkingTemperature.lean give the energy derivative and temperature positivity. FirstLaw.lean establishes the first law for positive mass.

Next: invert the Hawking temperature relation, differentiate energy with respect to temperature and prove the heat capacity formula and its negative sign.
