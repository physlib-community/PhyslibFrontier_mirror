Done: QFT/PerturbationTheory/CombinedDenominator proves the two-line identity, a powered version and the nonempty list formula. combinedDenominatorSimplexAverage includes the factorial and uses nested unit intervals, not a delta function. Use scalarPropagator_mul_eq_integral directly for the bubble.

Done: SchwingerKernel proves joint integrability and both integration formulas. ScalarPropagator/PowerIntegral gives the unnormalised loop integral. DimensionalMasterIntegral proves the normalised master integral for d < 2n, defines its real-dimensional continuation and extracts the squared-line pole at fixed positive Δ.

Next: complete the square for the scalar bubble, justify momentum and parameter exchange, and integrate the pole coefficient. Use mul_dimensionalMasterIntegral_two for a continuous extension after multiplying by ε; the fixed-Δ limit alone does not justify exchanging limit and integration.

The independent scalarPropagator is in ScalarPropagator/Basic. CombinedDenominator/Basic uses AffineMap.lineMap for hasDerivAt_combinedDenominator. Normalisation uses combinedDenominator_self.

Done: both parameter identities document the weights and denominators. The powered proof uses scalarPropagator_eq_inv.

Done: updated propagator imports and shared schwingerGammaArgument_pos across the three convergence arguments.

Done: documented the gamma product, Gaussian factor and explicit convergence thresholds.
