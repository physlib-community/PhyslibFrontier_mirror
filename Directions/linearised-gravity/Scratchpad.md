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
- Physlib's time coordinate is `c t`, so with units kept the constant is `16πG/c^4`. Pass
  `G / c.val ^ 4` as the coupling of `LinearizedEinsteinEquation`, as in `OfNewtonianPotential.lean`.
- A time-independent perturbation is assumed as `∀ μ ν, ∂_ (Sum.inl 0) (fun y => h y μ ν) = 0`.
  A static field is `fun x => f x.space`.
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
- `General/StressEnergyTensorField/Basic.lean` and `LinearizedEinsteinEquation.lean`: the source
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

- `SecondBianchiIdentity.lean`: differential Bianchi identity, both contractions and
  `linearizedEinsteinTensor_contracted_bianchi` for C³ perturbations. `LinearizedEinsteinEquation.lean`
  now derives source symmetry, differentiability and local conservation for nonzero G.

- `TransverseTraceless.lean` and `OfPolarizations.lean`: classified algebraically transverse traceless fields for the z axis
  by plus and cross fields, derived harmonic constraints and vacuum wave equations, and proved
  gauge invariance of the second coordinate time derivatives between such representatives.

- `SpaceTime/PlaneProfile.lean` and `MetricPerturbation/PlaneWave.lean`: constructed arbitrary
  real profiles of ct - s z, characterized vacuum slopes, and identified gauge-invariant
  second profile derivatives for both polarizations.

  Documented the common phase and vacuum condition and named the vanishing transverse
  derivatives by direction.

- `OfNewtonianPotential.lean`: the Newtonian limit of the field equation. The metric perturbation
  of a potential `Φ` is in harmonic gauge and solves the equation for `staticDust` (in
  `General/StressEnergyTensorField/StaticDust.lean`) exactly when `ΔΦ = 4πGρ`. Any
  time-independent solution with this source obeys Poisson's equation
  (`LinearizedEinsteinEquation.lean`). The components `R_i0j0` of the linearized Riemann tensor of a
  time-independent perturbation with `h_00 = 2Φ/c^2` are `-∂_i ∂_j Φ / c^2`
  (`LinearizedRiemannTensor.lean`). Derivatives and the d'Alembertian of static fields are in
  `SpaceTime/Derivatives.lean` and `DAlembertian.lean`.

## Next steps

1. The motion half of the Newtonian limit: a slowly moving test body obeys `d²x/dt² = -∇Φ`. It
   needs the geodesic equation to first order in `h`.
2. Prove that `linearizedRiemannTensor` is the first order part of the full Riemann tensor of
   `η + ε h`. So far the formula is the definition. It needs Christoffel symbols of a metric in
   coordinates, which Physlib does not have.

## Tips

- Contractions are written as single sums `∑ μ, η μ μ * ...`, since `η` is diagonal.
- The pointwise sum rule for derivatives is `SpaceTime.fun_deriv_add`, not `deriv_fun_add`.
- `SpaceTime.deriv_const_zero` is the derivative of the zero field `0`. Physlib's `deriv_zero` is
  only for the real function `fun _ => 0`.
- arXiv's PDF of Carroll's notes does not decode in the web fetch tool, and the ar5iv page stops
  before chapter 6. The chapter is readable at
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html> (NASA/IPAC Extragalactic
  Database). It shows equation numbers, but the equations are images.
