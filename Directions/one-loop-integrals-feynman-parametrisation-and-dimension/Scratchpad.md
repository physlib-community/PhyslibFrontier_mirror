Done: QFT/PerturbationTheory/CombinedDenominator proves the two-line identity, a powered version and the nonempty list formula. combinedDenominatorSimplexAverage includes the factorial and uses nested unit intervals, not a delta function. Use scalarPropagator_mul_eq_integral directly for the bubble.

Next: prove the convergent Euclidean master integral with the momentum measure factor, define its dimensional continuation, then complete the square for the bubble and extract the pole at d = 4 − 2ε.

The independent scalarPropagator is in ScalarPropagator. CombinedDenominator/Basic uses AffineMap.lineMap for hasDerivAt_combinedDenominator. Normalisation uses combinedDenominator_self.

Done: both parameter identities document the weights and denominators. The powered proof uses scalarPropagator_eq_inv.
