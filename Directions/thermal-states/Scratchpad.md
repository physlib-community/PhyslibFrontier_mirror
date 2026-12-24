Done: CanonicalEnsemble/GibbsDensityMatrix and HamiltonianMatrix give the Gibbs density matrix and hamiltonianMatrix in the energy basis, positivity and unit trace for nonempty finite ensembles, the trace formula for any operator and agreement of the Hamiltonian expectation with meanEnergy. No prior thermal state API found in Frontier.

Done: hamiltonianMatrix_apply_self simplifies diagonal entries in the mean energy proof.

Done (finite KMS step, Birke–Fröhlich §2.1, equations (2.1), (2.3), (2.4)):

- HamiltonianMatrix: hamiltonianMatrix_isHermitian, and exp_smul_hamiltonianMatrix (the exponential of a multiple of the Hamiltonian is diagonal), with its addition and inverse laws.
- New file CanonicalEnsemble/ToFiniteTarget: `toFiniteTarget` is Physlib's `QuantumMechanics.FiniteTarget` on `EuclideanSpace ℂ ι` with Hamiltonian `Matrix.toEuclideanCLM hamiltonianMatrix`. toFiniteTarget_timeEvolution writes Physlib's `timeEvolution t` as the matrix `e^{-itH/ℏ}`.
- GibbsDensityMatrix: gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix, the density matrix is `e^{-βH} / Z` for a finite ensemble.
- New file CanonicalEnsemble/HeisenbergEvolution: `heisenbergEvolution z` is `A ↦ e^{izH/ℏ} A e^{-izH/ℏ}` at complex time `z`, as an `AlgEquiv` of `Matrix ι ι ℂ`. It has the matrix entries (heisenbergEvolution_apply), group law, inverse, adjoint, and conservation of diagonal observables, energy and trace. toEuclideanCLM_heisenbergEvolution shows that at real times it is conjugation by `toFiniteTarget.timeEvolution`.
- Same file: the Gibbs state is stationary (heisenbergEvolution_gibbsDensityMatrix, trace_gibbsDensityMatrix_mul_heisenbergEvolution), and satisfies the KMS identity `kms_condition` with imaginary time shift `iℏβ`.

Notes: `ℏ` is kept (Physlib's `Constants.ℏ`), so the KMS shift is `I * ℏ * β`, not `I * β` as in Birke–Fröhlich. Times are plain `ℂ`, real times are cast from `ℝ`. Proofs go through heisenbergEvolution_apply (entries) or gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul (`ρ A = α_{iℏβ}(A) ρ`); both are short to reuse. To move `NormedSpace.exp` through `Matrix.toEuclideanCLM`, use `NormedSpace.map_exp` under `open scoped Matrix.Norms.Operator`, with continuity from `LinearMap.continuous_of_finiteDimensional` (see toFiniteTarget_timeEvolution).

Next, not started:

1. Define C*-dynamical systems (a C*-algebra with a one-parameter group of *-automorphisms) and KMS states through correlations analytic in the strip `0 < Im z < β` (Birke–Fröhlich §2.2, equation (2.8)). Nothing for this exists in Frontier yet. Check Physlib's ProbabilisticTheory/CStarAlgebra for states to build on.
2. Show the finite Gibbs state is an instance: `heisenbergEvolution` at real times as a *-automorphism group of `Matrix ι ι ℂ` (conjTranspose_heisenbergEvolution_ofReal gives the star property), and `kms_condition` as the KMS property at inverse temperature `ℏβ`.
3. Consequences of the KMS condition in general: stationarity (2.9), and for finite systems uniqueness (a KMS state of the matrix algebra is the Gibbs state).
