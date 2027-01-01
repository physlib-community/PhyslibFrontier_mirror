Done: `StatisticalMechanics/CanonicalEnsemble/VariationalFreeEnergy.lean` has the free energy
of a distribution (`variationalFreeEnergy`), its excess over the Helmholtz free energy as `k_B T`
times the relative entropy, the lower bound, and the Gibbs distribution as the only minimizer,
all for `T > 0`. At `T = 0` the library's `μProd` is uniform and the principle does not hold
in general.
Nothing remains.

A distribution is a probability measure `P` with `pᵢ = P.real {i}`, not a function, so that the relative
entropy is Mathlib's `klDiv` and its zero set comes from `klDiv_eq_zero_iff`. `toReal_klDiv_μProd`
in `Finite.lean` gives the sum `∑ᵢ pᵢ log (pᵢ / qᵢ)`.
