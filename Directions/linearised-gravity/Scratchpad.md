# Linearised gravity: scratchpad

## Conventions

- Namespace `GeneralRelativity.MetricPerturbation`, files in
  `PhyslibFrontier/Relativity/General/MetricPerturbation/`. American spelling in names
  (`linearizedRiemannTensor`), as in Physlib's `LinearizedEquationOfMotion`.
- `η` is Physlib's `minkowskiMatrix`, of signature `(+, -, ..., -)`. Carroll uses `(-, +, ..., +)`.
  The direction's formulas keep their form. Changing the signature flips the sign of `η_μν`,
  `h_μν`, `R_μνρσ`, `□` and the trace-reversed perturbation. The trace of `h` and the Ricci and
  Einstein tensors with lower indices do not change, nor does `T_μν` with `T_00` the energy
  density. The scalar curvature changes sign. So `□h̄_μν = -16πG T_μν` holds as written, with
  `□` the `SpaceTime.dAlembertian` of
  `PhyslibFrontier/SpaceAndTime/SpaceTime/DAlembertian.lean`.
- Physlib's time coordinate is `c t`, so with units kept the constant is `16πG/c^4`.
- A perturbation is a structure of its components with lower indices, `h x μ ν`, and a proof of
  symmetry. Smoothness is a hypothesis `ContDiff ℝ n h.val`, as for `ElectromagneticPotential`.
- The gauge parameter `ξ` is a `Lorentz.CoVector` field. Its smoothness is assumed component by
  component, `∀ μ, ContDiff ℝ 3 (fun x => ξ x μ)`.

## Done

- `Basic.lean`: `MetricPerturbation`, addition, the perturbed metric `metric`, `contDiff_component`
  and `deriv_deriv_add`.
- `GaugeTransformation.lean`: `gaugeTransform`, composition of two gauge transformations,
  `contDiff_gaugeTransform` and `deriv_deriv_gaugeTransform`. A pure gauge perturbation is
  `gaugeTransform ξ 0`; it has no definition of its own.
- `LinearizedRiemannTensor.lean`: `linearizedRiemannTensor`, additivity, the index symmetries, the
  first Bianchi identity, and gauge invariance (`linearizedRiemannTensor_gaugeTransform`).
- `Trace.lean`: `trace`, how it changes under a gauge transformation, its second derivatives
  (`deriv_deriv_trace`) and d'Alembertian (`dAlembertian_trace`).
- `LinearizedRicciTensor.lean`: `linearizedRicciTensor`, symmetry, gauge invariance, and its formula
  in terms of `h_μν` (`linearizedRicciTensor_eq`).
- `LinearizedScalarCurvature.lean`: `linearizedScalarCurvature`, gauge invariance, and
  `linearizedScalarCurvature_eq`, which says `R = ∂^μ ∂^ν h_μν - □h.trace`.
- `LinearizedEinsteinTensor.lean`: `linearizedEinsteinTensor`, additivity, symmetry and gauge
  invariance, the trace in arbitrary dimension, recovery of Ricci from Einstein and the
  equivalence of the vacuum equations for `d ≠ 1`.
- `SpaceTime.deriv_sum_const_mul` in `PhyslibFrontier/SpaceAndTime/SpaceTime/Derivatives.lean`: the
  derivative of a contraction `∑ μ, η μ μ * f μ x`.

- `TraceReverse.lean`: trace reversal, its trace, trace negation (`trace_traceReverse_eq_neg`)
  and involution in four spacetime dimensions,
  derivatives, wave operator and divergence. Added `SpaceTime.deriv_const_mul`
  and `SpaceTime.deriv_sub_const_mul`.
- `Divergence.lean`: `divergence` and its component formula.
- `General/StressEnergyTensorField.lean` and `LinearizedEinsteinEquation.lean`: the source
  and field equation independent of gauge.
- `HarmonicGauge.lean`: harmonic gauge, Ricci, scalar
  and Einstein tensors in this gauge,
  and the sourced wave equation equivalence for `c = 1`.

- Harmonic gauge proofs use `linearizedScalarCurvature_eq_sum`, `linearizedEinsteinTensor_apply`
  and `linearizedEinsteinEquation_iff` for the component formulas.

- Clarified the wave operator subtraction and linked both stress-energy passages on page 11.

- Documented that the source type imposes neither symmetry nor conservation and made the
  pointwise subtraction in `deriv_sub_const_mul` explicit.

- Gauge fixing: first derivatives in `GaugeTransformation.lean` and `Trace.lean`, the shift of
  trace-reversed divergence in `TraceReverse.lean`, and gauge invariance of the sourced equation
  in `LinearizedEinsteinEquation.lean`. `HarmonicGauge.lean` characterizes gauge fixing, residual
  freedom and trace removal, and derives the transformed wave equations given a gauge parameter.

## Next steps

1. The second Bianchi identity `∂_κ R_μνρσ + ∂_ρ R_μνσκ + ∂_σ R_μνκρ = 0`, the contracted identity
   `∂_ν R = 2 ∂^μ R_μν`, and the vanishing divergence of the linearized Einstein tensor. See the tip
   below.
2. Package the field equation with physical constants and units restored, and derive source
   conservation from the Bianchi identity.
3. Plane gravitational waves with two transverse traceless polarisations. See
   `PhyslibFrontier/SpaceAndTime/SpaceTime/PlaneWave.lean`.
4. The Newtonian limit, `h_00 = 2Φ/c^2` in our signature, giving Poisson's equation.
5. Prove that `linearizedRiemannTensor` is the first order part of the full Riemann tensor of
   `η + ε h`. So far the formula is the definition. It needs Christoffel symbols of a metric in
   coordinates, which Physlib does not have.

## Tips

- Contractions are written as single sums `∑ μ, η μ μ * ...`, since `η` is diagonal.
- For the second Bianchi identity, first prove the formula for `∂_κ R_μνρσ` in third derivatives of
  `h`, for `h` of class `C^3`. Then rewrite with `∂_α ∂_β ∂_γ f = ∂_γ ∂_β ∂_α f`, which is
  three uses of `deriv_commute`, and finish with `ring`. The contracted identity follows from the
  case `κ = ν, μ = ρ = β, ν = σ = α`, with `deriv_sum_const_mul` and `Finset.sum_comm`. These two
  identities were built this way in Lean, but left out to keep the change small. The divergence of
  the Einstein tensor was not finished.
- The pointwise sum rule for derivatives is `SpaceTime.fun_deriv_add`, not `deriv_fun_add`.
- arXiv's PDF of Carroll's notes does not decode in the web fetch tool, and the ar5iv page stops
  before chapter 6. The chapter is readable at
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html> (NASA/IPAC Extragalactic
  Database). It shows equation numbers, but the equations are images.
