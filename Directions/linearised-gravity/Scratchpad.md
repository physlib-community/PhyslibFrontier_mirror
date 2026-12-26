# Linearised gravity: scratchpad

## Conventions

- Namespace `GeneralRelativity.MetricPerturbation`, files in
  `PhyslibFrontier/Relativity/General/MetricPerturbation/`. American spelling in names
  (`linearizedRiemannTensor`), as in Physlib's `LinearizedEquationOfMotion`.
- `η` is Physlib's `minkowskiMatrix`, of signature `(+, -, ..., -)`. Carroll uses `(-, +, ..., +)`.
  The direction's formulas keep their form. Changing the signature flips the sign of `η_μν`,
  `h_μν`, `R_μνρσ`, `□` and the trace-reversed perturbation. The trace of `h` and the Ricci and
  Einstein tensors with lower indices do not change, nor does `T_μν` with `T_00` the energy
  density. So `□h̄_μν = -16πG T_μν` holds as written, with `□` the `SpaceTime.dAlembertian` of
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

## Next steps

1. The linearized Ricci tensor (`η^μρ R_μνρσ`), the scalar curvature and the Einstein tensor, with
   gauge invariance and the formula for the Ricci tensor in terms of `h_μν`. The second Bianchi
   identity and the vanishing divergence of the Einstein tensor belong here.
2. The trace-reversed perturbation `h̄_μν = h_μν - ½ η_μν h`, whose trace is `-h` in four
   dimensions, and the harmonic gauge condition. How the condition changes under a gauge
   transformation (`□ξ_ν` appears).
3. The linearized Einstein equation, and its form `□h̄_μν = -16πG T_μν` in harmonic gauge.
4. Plane gravitational waves with two transverse traceless polarisations. See
   `PhyslibFrontier/SpaceAndTime/SpaceTime/PlaneWave.lean`.
5. The Newtonian limit, `h_00 = 2Φ/c^2` in our signature, giving Poisson's equation.
6. Prove that `linearizedRiemannTensor` is the first order part of the full Riemann tensor of
   `η + ε h`. So far the formula is the definition. It needs Christoffel symbols of a metric in
   coordinates, which Physlib does not have.

## Tips

- The pointwise sum rule for derivatives is `SpaceTime.fun_deriv_add`, not `deriv_fun_add`.
- arXiv's PDF of Carroll's notes does not decode in the web fetch tool, and the ar5iv page stops
  before chapter 6. The chapter is readable at
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html> (NASA/IPAC Extragalactic
  Database). It shows equation numbers, but the equations are images.
