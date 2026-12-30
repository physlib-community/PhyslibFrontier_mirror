Done: QFT/PerturbationTheory/CombinedDenominator proves the two-line identity, a powered version and the nonempty list formula. combinedDenominatorSimplexAverage includes the factorial and uses nested unit intervals, not a delta function. Use scalarPropagator_mul_eq_integral directly for the bubble.

Done: SchwingerKernel proves joint integrability and both integration formulas. ScalarPropagator/PowerIntegral gives the unnormalised loop integral. DimensionalMasterIntegral proves the normalised master integral for d < 2n, defines its real-dimensional continuation and extracts the squared-line pole at fixed positive Δ.


The independent scalarPropagator is in ScalarPropagator/Basic. CombinedDenominator/Basic uses AffineMap.lineMap for hasDerivAt_combinedDenominator. Normalisation uses combinedDenominator_self.

Done: both parameter identities document the weights and denominators. The powered proof uses scalarPropagator_eq_inv.

Done: updated propagator imports and shared schwingerGammaArgument_pos across the three convergence arguments.

Done: documented the gamma product, Gaussian factor and explicit convergence thresholds.

Done: ScalarBubble combines two positive squared masses, completes the square and proves joint integrability for d < 4. DimensionalIntegral connects the momentum integral to the real-dimensional definition and proves the integrated pole coefficient by continuity. All requested cases are covered.

Done: EffectiveMassSquared documents the parameter-dependent momentum shift. EffectiveMassSquared also collects continuity results. Kernel proves joint integrability. Integrand groups both parameter identities.
