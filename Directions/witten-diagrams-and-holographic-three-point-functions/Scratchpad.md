# Witten diagrams: notes

## Done

All files are in `QFT/EuclideanAdS/`, beside the AdS₄ files of another direction.

- A bulk point is a pair `p = (z, x) : ℝ × Space d` everywhere, and the Laplacian on the boundary
  is Physlib's `Space.laplacian`.
- `Basic.lean` (shared with the AdS₄ files): `EuclideanAdS d` (the radius).
- `LaplaceBeltrami.lean`: `laplaceBeltrami` on fields of `p` and its expanded form.
- `Inversion.lean`: the bulk inversion `(z, x) / (z² + ‖x‖²)` and that it is
  `EuclideanGeometry.inversion 0 1` on the boundary. It is an involution of all of `ℝ × Space d`
  (`inversion_inversion`, with `inversion 0 = 0`), inverts `z² + ‖x‖²`, keeps `0 < z`
  (`inversion_fst_pos_iff`), is measurable (`measurableEmbedding_inversion`), and at `z > 0` has
  derivative `hasFDerivAt_inversion` with Jacobian determinant `det_fderiv_inversion`.
- `ScalarBulkToBoundaryPropagator.lean`: the unnormalised propagator
  `EuclideanAdS.scalarBulkToBoundaryPropagator`, its Klein–Gordon equation for
  `massSq * radius² = Δ(Δ − d)`, and covariance under boundary translations, rotations, dilations
  and inversion. `scalarBulkToBoundaryPropagator_zero_inversion`: the propagator from the origin
  at `inversion p` is `z ^ Δ`, the propagator from the boundary point at infinity.
- `VolumeMeasure.lean`: `EuclideanAdS.volumeMeasure`, the measure `(radius/z)^(d+1) dz dx` on
  `z > 0` as a `withDensity` of the restricted Lebesgue measure. Integrals against it as weighted
  integrals over the half space, `0 < z` almost everywhere, and `MeasurePreserving` for boundary
  translations, rotations, dilations and the inversion
  (`measurePreserving_volumeMeasure_inversion`, `integral_comp_inversion_volumeMeasure`).
- `ThreePointWittenDiagram.lean`: `EuclideanAdS.threePointWittenDiagram A Δ y`, the integral of
  three propagators against `A.volumeMeasure` with `Δ y : Fin 3 → _`, without the coupling. It is
  nonnegative, symmetric under permuting the three operators, depends only on the separations,
  is invariant under boundary rotations and has weight `-∑ i, Δ i` under dilations. Under the
  inversion of the boundary points in the sphere of centre `c` and radius `R`, none of them at
  `c`, it picks up `∏ i, ((dist (y i) c / R) ^ 2) ^ Δ i` (`threePointWittenDiagram_inversion`).
- `ThreePointWittenDiagramAtInfinity.lean`: `EuclideanAdS.threePointWittenDiagramAtInfinity A Δ y₀
  y₁`, the integral of `K_(Δ 0)(y₀) K_(Δ 1)(y₁) z ^ Δ 2` against `A.volumeMeasure`: the diagram
  with its third operator at infinity. It is symmetric under exchanging the two finite operators,
  translation and rotation invariant, and has weight `Δ 2 − Δ 0 − Δ 1` under dilations. So for
  `y₀ ≠ y₁` and any unit vector `u` it is `dist y₀ y₁ ^ (Δ 2 − Δ 0 − Δ 1)` times its value at
  `(u, 0)` (`threePointWittenDiagramAtInfinity_eq_dist_rpow_mul`).
- The conformal three-point form, equations (20), (21) and (24) of Freedman et al., in
  `ThreePointWittenDiagram.lean` (which now imports the file above). For `y 2 = 0` the diagram is
  `(‖y 0‖²) ^ (-Δ 0) (‖y 1‖²) ^ (-Δ 1)` times the diagram at infinity at the inverted points
  (`threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_inversion`, using the new
  `scalarBulkToBoundaryPropagator_apply_inversion`). For three distinct points and a unit vector
  `u`, `threePointWittenDiagram_eq_div_dist_rpow` gives the diagram as
  `threePointWittenDiagramAtInfinity Δ u 0` divided by the three powers of the separations.
- Schwinger parametrisation of the diagram at infinity, the first step towards the coefficient.
  `ScalarBulkToBoundarySchwingerKernel.lean`: the kernel
  `z ^ Δ s ^ (Δ − 1) exp (−s (z² + ‖x − y‖²))`, whose integral over `s > 0` is `Γ(Δ)` times the
  propagator (`integral_scalarBulkToBoundarySchwingerKernel`, for `Δ > 0`, `z > 0`).
  `ThreePointSchwingerIntegrand.lean`: `EuclideanAdS.threePointSchwingerIntegrand Δ s t`, which is
  `s ^ (Δ 0 − 1) t ^ (Δ 1 − 1) (s + t) ^ (−(Δ 0 + Δ 1 + Δ 2)/2) exp (−s t/(s + t))`. For
  `0 < Δ 0`, `0 < Δ 1`, `d < Δ 0 + Δ 1 + Δ 2` and `‖u‖ = 1`, with
  `C = radius ^ (d + 1) π ^ (d/2) / 2 * Γ((Δ 0 + Δ 1 + Δ 2 − d)/2)`:
  - `integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi` (in the kernel's file, with
    real `Δ₀ Δ₁ Δ₂`): at a bulk point with `z > 0`, the integral over `s, t > 0` of the two
    kernels (from any `y₀`, `y₁`) times `z ^ Δ₂` is `Γ(Δ₀) Γ(Δ₁)` times the two propagators
    times `z ^ Δ₂`, the diagram's integrand.
  - `integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure`: the bulk integral of the two
    kernels times `z ^ Δ 2`, at fixed `s, t > 0`, is `C * threePointSchwingerIntegrand Δ s t`.
  - Both integrals are positive (the same names with `_pos`). The positivity of the constants
    and of the integrands is used only there; later proofs take nonnegativity and integrability
    (`Integrable.of_integral_ne_zero`) from these two lemmas.
  - `lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand`:
    the lower integral over anti-de Sitter space of `ofReal (Γ(Δ 0) Γ(Δ 1) * integrand)` of the
    diagram equals the lower integral over `Ioi 0 ×ˢ Ioi 0` of
    `ofReal (C * threePointSchwingerIntegrand Δ q.1 q.2)`. The constants are inside `ofReal`.
  - `threePointWittenDiagramAtInfinity_eq_integral_threePointSchwingerIntegrand`: the same for
    the real integrals, `Γ(Δ 0) Γ(Δ 1) * threePointWittenDiagramAtInfinity Δ u 0 = C * ∫ ...`,
    true also when both diverge.
- The coefficient, equation (23) of Freedman et al. (their `a = Δ 0 + Δ 1 + Δ 2 − d − 1`,
  `b = Δ 0`, `c = Δ 1`). Write `h₀ : Δ 0 < Δ 1 + Δ 2`, `h₁ : Δ 1 < Δ 2 + Δ 0`,
  `h₂ : Δ 2 < Δ 0 + Δ 1` (they give `0 < Δ i`) and `hd : d < Δ 0 + Δ 1 + Δ 2`.
  - `Mathematics/ForMathlib/Analysis/SpecialFunctions/Gamma/Beta.lean`: the Beta integral over
    the half line, `∫ x ^ (u − 1) (1 + x) ^ (−(u + v)) = Γ(u) Γ(v) / Γ(u + v)` for `u, v > 0`
    (`Real.lintegral_rpow_mul_one_add_rpow_Ioi`, and `integrableOn_…`, `integral_…`).
  - `ThreePointSchwingerIntegrand.lean`, section B: under `h₀ h₁ h₂` the integral of
    `threePointSchwingerIntegrand` over `s, t > 0` is
    `Γ((Δ 0 + Δ 1 − Δ 2)/2) Γ((Δ 1 + Δ 2 − Δ 0)/2) Γ((Δ 2 + Δ 0 − Δ 1)/2) / Γ(Δ 2)`
    (`lintegral_threePointSchwingerIntegrand`, `integrableOn_…`, `integral_…`), by `t = s r`
    (`mul_threePointSchwingerIntegrand_mul`), a Gamma integral in `s` and the Beta integral in `r`.
  - `ThreePointCoefficient.lean`: `EuclideanAdS.threePointCoefficient A Δ`, which is
    `radius ^ (d + 1) π ^ (d/2) / 2 * Γ((Δ 0 + Δ 1 + Δ 2 − d)/2)` times the three Gamma functions
    above, divided by `Γ(Δ 0) Γ(Δ 1) Γ(Δ 2)`. Under `h₀ h₁ h₂ hd` it is positive, it is the
    diagram at infinity at unit separation
    (`threePointWittenDiagramAtInfinity_eq_threePointCoefficient`), the diagram at infinity at
    any `y₀ ≠ y₁` is `dist y₀ y₁ ^ (Δ 2 − Δ 0 − Δ 1)` times it, and for three distinct points
    `threePointWittenDiagram_eq_threePointCoefficient_div_dist_rpow` gives the diagram as the
    coefficient divided by the three powers of the separations. This is equation (25) up to the
    sign and the normalisation of the propagators.
  - `ThreePointWittenDiagramConvergence.lean`: convergence of the three-point diagram at three
    distinct points under `h₀ h₁ h₂ hd`, `threePointWittenDiagram_pos` and
    `integrable_prod_scalarBulkToBoundaryPropagator` (integrability follows from the nonzero
    value, `Integrable.of_integral_ne_zero`). Results about the diagram that need the coefficient
    go in this file or a new one, since `ThreePointWittenDiagram.lean` is imported by
    `ThreePointCoefficient.lean`.
- The normalised propagator and three-point function, equations (11), (12) and (25) of Freedman
  et al.
  - `ScalarBulkToBoundaryPropagatorBoundaryIntegral.lean`: the integral of the unnormalised
    propagator over the boundary position `x` of the bulk point, for `d/2 < Δ` and `z > 0`, is
    `π ^ (d/2) Γ(Δ − d/2) / Γ(Δ) * z ^ (d − Δ)` (`integral_scalarBulkToBoundaryPropagator`, with
    `integrable_…`), from the Gaussian integral of the kernel over `x`
    (`integral_scalarBulkToBoundarySchwingerKernel_mk`, section D of the kernel's file) and
    Tonelli. The lower-integral step keeps `Γ(Δ)` inside `ofReal` and is named after that
    integrand, `lintegral_ofReal_Gamma_mul_scalarBulkToBoundaryPropagator`.
  - `NormalizedScalarBulkToBoundaryPropagator.lean`:
    `EuclideanAdS.normalizedScalarBulkToBoundaryPropagator Δ y p`, the propagator times
    `Γ(Δ) / (π ^ (d/2) Γ(Δ − d/2))`. The constant is written out in the definition, there is no
    separate definition for it. Its integral over `x` is `z ^ (d − Δ)`, it is positive for
    `d/2 < Δ`, measurable, and solves the Klein–Gordon equation (through the new
    `laplaceBeltrami_const_mul` in `LaplaceBeltrami.lean`, which needs no differentiability).
  - `ThreePointFunction.lean`: `EuclideanAdS.threePointFunction A coupling Δ y`, minus the
    coupling times the integral of three normalised propagators. It is
    `-coupling * ∏ i, Γ(Δ i) / (π ^ (d/2) Γ(Δ i − d/2))` times `threePointWittenDiagram`
    (always), symmetric under permuting the operators, and under `h₀ h₁ h₂ hd` at three distinct
    points `threePointFunction_eq_div_dist_rpow` is equation (25), with `radius ^ (d + 1)` for
    a general radius. That lemma does not need `d/2 < Δ i`: if some `Γ(Δ i − d/2)` is zero in
    Lean both sides are zero.
- The delta function on the boundary and the field built from a boundary value, equations (10),
  (12), (13) and (15) of Freedman et al.
  - `ScalarBulkToBoundaryPropagator.lean`: `scalarBulkToBoundaryPropagator_comm` (exchange of the
    boundary point and the boundary position of the bulk point) and
    `scalarBulkToBoundaryPropagator_eq_rpow_neg_mul`, the propagator at `z > 0` as `z ^ (-Δ)`
    times the propagator from the origin at `(1, z⁻¹ • (x − y))`.
  - `NormalizedScalarBulkToBoundaryPropagator.lean`: the same exchange symmetry, covariance under
    translations, rotations and dilations (`…_add`, `…_linearIsometryEquiv`, `…_smul`), and
    section C, the delta function. For `d/2 < Δ`, as `z` goes to zero from above, the integral
    over `x` of `z ^ (Δ − d)` times the normalised propagator from `y` times `f x` tends to `f y`:
    `tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul` for `f` integrable
    and continuous at `y` (Mathlib's `tendsto_integral_comp_smul_smul_of_integrable'`), and the
    same name with `_of_bounded` for `f` bounded and continuous (dominated convergence after
    `x = y + z • u`).
  - `ScalarBulkField.lean`: `EuclideanAdS.scalarBulkField Δ φ₀ p`, the integral over the boundary
    points `y` of the normalised propagator from `y` to `p` times `φ₀ y`. A constant boundary
    value gives `c * z ^ (d − Δ)`, the field is nonnegative for a nonnegative boundary value,
    covariant under translations and rotations of the boundary value, and
    `scalarBulkField_comp_smul` gives weight `Δ − d` under dilations. Near the boundary
    `z ^ (Δ − d)` times the field at `(z, x)` tends to `φ₀ x` (`tendsto_rpow_mul_scalarBulkField`
    and `…_of_bounded`, with the two classes of boundary value above).
- The range of convergence of the diagram at infinity. Write `tri` for the three triangle
  inequalities `h₀ ∧ h₁ ∧ h₂` above.
  - `Mathematics/ForMathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean`: lower integrals
    that are infinite, `Real.lintegral_ofReal_rpow_Ioo_eq_top` (`x ^ p` on `(0, t)`, `p ≤ -1`),
    `Real.lintegral_ofReal_rpow_Ioi_eq_top` (`x ^ p` on `(t, ∞)`, `-1 ≤ p`) and
    `Real.lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top` (the Gamma integral for `a ≤ 0`, any `r`).
    `Gamma/Beta.lean`, section B: `Real.lintegral_rpow_mul_one_add_rpow_Ioi_eq_top`, the Beta
    integral over the half line is infinite when `u ≤ 0` or `v ≤ 0`.
  - `ThreePointSchwingerIntegrand.lean`, section B, now split into
    `lintegral_threePointSchwingerIntegrand_eq_lintegral_lintegral` (the substitution `t = s r`
    and Tonelli, no hypothesis), `lintegral_mul_threePointSchwingerIntegrand_mul` (the integral
    over `s` at fixed `r`, for `h₂`) and the same name with `_eq_top` (for `Δ 0 + Δ 1 ≤ Δ 2`).
    From these, `lintegral_threePointSchwingerIntegrand_eq_top` (infinite when a triangle
    inequality fails) and `integrableOn_threePointSchwingerIntegrand_iff` (integrable iff `tri`,
    no other hypothesis).
  - `ThreePointWittenDiagramAtInfinityConvergence.lean`: `threePointWittenDiagramAtInfinity_pos`
    and `integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow` (positive and convergent at
    `y₀ ≠ y₁` under `h₀ h₁ h₂ hd`). Integrability of the integrand is unchanged under
    translations, rotations and dilations of the two boundary points (the same name with
    `_add_iff`, `_linearIsometryEquiv_iff`, `_smul_iff`), so at `y₀ ≠ y₁` it is equivalent to
    integrability at `(u, 0)` with `‖u‖ = 1` (`_iff_of_norm_eq_one`). The result is
    `integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff`: for `0 < Δ 0`, `0 < Δ 1`, `hd`
    and `y₀ ≠ y₁`, the integrand of the diagram at infinity is integrable iff `tri`.
- The range of convergence of the three-point diagram, with no hypothesis on the signs of the
  scaling dimensions.
  - `VolumeMeasure.lean`: `lintegral_volumeMeasure` (a lower integral against the volume measure
    as a weighted lower integral over `0 < z`), and section C, two criteria for a lower integral
    over anti-de Sitter space to be infinite. `lintegral_volumeMeasure_eq_top_of_forall_mem_Ioo_prod`:
    the field is at least `C * z ^ a` with `a ≤ d` on `Ioo 0 1 ×ˢ s`, `s` of positive volume
    (divergence at the boundary). `lintegral_volumeMeasure_eq_top_of_forall_norm_lt`: the field is
    at least `C * z ^ a` with `0 ≤ a` on the cone `M < z`, `‖x‖ < z` (divergence at large `z`).
  - `ScalarBulkToBoundaryPropagator.lean`: two lower bounds on the propagator, for any sign of
    `Δ`. `rpow_mul_min_le_scalarBulkToBoundaryPropagator` (`z ^ Δ` times a constant, when
    `z² + ‖x − y‖²` lies between two positive bounds) and
    `rpow_neg_mul_min_le_scalarBulkToBoundaryPropagator` (`z ^ (-Δ)` times a constant, when
    `‖x − y‖ ≤ 2 z`).
  - `ThreePointWittenDiagramAtInfinityConvergence.lean`, section C: the integrand of the diagram
    at infinity is not integrable when `Δ 0 + Δ 1 + Δ 2 ≤ d` and `y₀ ≠ y₁`
    (`not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow`) or when `Δ 0 + Δ 1 ≤ Δ 2`, at
    any two points (the same name with `_of_add_le`). Neither needs positive scaling dimensions.
    With `_iff_of_pos`: for `0 < Δ 0`, `0 < Δ 1` and `y₀ ≠ y₁` it is integrable iff `tri` and
    `d < Δ 0 + Δ 1 + Δ 2`.
  - `ThreePointWittenDiagramConvergence.lean` (now imports the file above): integrability of
    `∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p` is unchanged under translations and
    permutations of the three operators (`integrable_prod_scalarBulkToBoundaryPropagator_add_iff`,
    `…_comp_perm_iff`), and for `y 0 ≠ y 2`, `y 1 ≠ y 2` it is equivalent to integrability of the
    integrand at infinity at the points `inversion 0 1 (y i - y 2)` (`…_iff_inversion`). It fails
    for `Δ 0 + Δ 1 + Δ 2 ≤ d` (`not_integrable_prod_scalarBulkToBoundaryPropagator`) and for
    `Δ 0 + Δ 1 ≤ Δ 2` (`…_of_add_le`). The result is
    `integrable_prod_scalarBulkToBoundaryPropagator_iff`: at three distinct points the integrand is
    integrable iff `tri` and `d < Δ 0 + Δ 1 + Δ 2`, with no other hypothesis.
- The operator at infinity as a limit, the symmetry of the coefficient and the AdS₄ propagator.
  - `ScalarBulkToBoundaryPropagator.lean`, section C: the propagator at `z > 0` is continuous in
    the boundary point (`continuous_scalarBulkToBoundaryPropagator_left`), and
    `‖y‖ ^ (2 * Δ)` times the propagator from `y` tends to `z ^ Δ` as `y` goes to infinity
    (`tendsto_norm_rpow_mul_scalarBulkToBoundaryPropagator_cobounded`, through the inversion).
  - `ThreePointWittenDiagram.lean`, section E: at three distinct points the diagram is
    `threePointWittenDiagramAtInfinity Δ (y 0) (y 1)` divided by
    `dist (y 1) (y 2) ^ (Δ 1 + Δ 2 − Δ 0) * dist (y 2) (y 0) ^ (Δ 2 + Δ 0 − Δ 1)`
    (`threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_div_dist_rpow`), and for
    `y₀ ≠ y₁`, `‖y₂‖ ^ (2 * Δ 2)` times the diagram at `![y₀, y₁, y₂]` tends to the diagram at
    infinity as `y₂` goes to infinity (`tendsto_norm_rpow_mul_threePointWittenDiagram_cobounded`).
    Neither has a hypothesis on the scaling dimensions. `ThreePointFunction.lean`, section C, has
    the same limit for the three-point function with its coupling and normalisation constants
    (`tendsto_norm_rpow_mul_threePointFunction_cobounded`).
  - `ThreePointWittenDiagramConvergence.lean`, section D:
    `integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_ne`, at `y₀ ≠ y₁` the integrand
    of the diagram at infinity is integrable iff `tri` and `d < Δ 0 + Δ 1 + Δ 2`, for scaling
    dimensions of any sign. It is stronger than the earlier `…_iff` and `…_iff_of_pos`, which stay
    in the upstream file because the new proof goes through
    `integrable_prod_scalarBulkToBoundaryPropagator_iff`.
  - `ThreePointCoefficient.lean`: `threePointCoefficient_eq_prod` (the coefficient with sums and
    products over `Fin 3`) and `threePointCoefficient_comp_perm` (unchanged under `Δ ∘ σ`).
  - `BulkToBoundaryPropagator.lean` (the AdS₄ file, which now imports
    `ScalarBulkToBoundaryPropagator.lean`): `bulkToBoundaryPropagator_slice_symm` and
    `bulkToBoundaryPropagator_eq_scalarBulkToBoundaryPropagator`, the AdS₄ propagator at `X` is
    the general-dimension one at `Space.slice 3 X`.
- Convergence, linearity and continuity of the field built from a boundary value, the first step
  towards its Klein–Gordon equation. Everything here is for `d/2 < Δ` and `z > 0`.
  - `ScalarBulkToBoundaryPropagator.lean`, new section D (derivatives are now E, the Klein–Gordon
    equation F): for `0 ≤ Δ`, `scalarBulkToBoundaryPropagator_le_rpow_neg` (the propagator is at
    most `z ^ (-Δ)`) and `scalarBulkToBoundaryPropagator_le_rpow_mul`, the propagator at
    `(z', x')` is at most `(2 (z² + z'² + ‖x − x'‖²) / (z z')) ^ Δ` times the propagator from the
    same boundary point at `(z, x)`. The constant does not depend on the boundary point. Also
    `continuousAt_scalarBulkToBoundaryPropagator`, continuity in the bulk point.
  - `NormalizedScalarBulkToBoundaryPropagator.lean`: the same three for the normalised propagator
    (`…_le_mul_rpow_neg`, `…_le_rpow_mul`, `continuousAt_…`),
    `measurable_normalizedScalarBulkToBoundaryPropagator_left` (measurable in the boundary point,
    a `fun_prop` lemma) and, in section B, `integrable_normalizedScalarBulkToBoundaryPropagator_left`
    (integrable over the boundary point). Also in section B, the integrand of the field:
    `fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * f y` is integrable for `f`
    integrable (`integrable_normalizedScalarBulkToBoundaryPropagator_mul`) or bounded and
    `AEStronglyMeasurable` (`…_mul_of_bounded`), and integrability at one bulk point is equivalent
    to integrability at any other (`…_mul_iff`, no hypothesis on `f`). They are in this file, not
    the field's, because their statements do not mention `scalarBulkField`.
  - `ScalarBulkField.lean`, sections D and E. With integrability of the integrands as hypotheses:
    `scalarBulkField_add`, `scalarBulkField_sub`, `scalarBulkField_mono` and
    `continuousAt_scalarBulkField`. Without: `scalarBulkField_zero`, `scalarBulkField_neg`, and
    `abs_scalarBulkField_le` (`|φ₀| ≤ C` gives `|field| ≤ C * z ^ (d − Δ)`, no measurability
    needed). `continuousOn_scalarBulkField` and `…_of_bounded` give continuity on `0 < z` for
    an integrable and for a bounded measurable boundary value.
- Derivatives of the field built from a boundary value: the radial derivative, the second radial
  derivative and the derivative along the boundary. Everything here is for `d/2 < Δ` and `z > 0`.
  - `NormalizedScalarBulkToBoundaryPropagator.lean`, new section D (the Klein–Gordon equation is
    now E). `hasDerivAt_…`, `hasDerivAt_deriv_…` (stated for the function `deriv fun s => …`) and
    `hasFDerivAt_…` for the normalised propagator, with the bounds `abs_deriv_…_le` (`Δ / z` times
    the propagator), `abs_deriv_deriv_…_le` (`(Δ ^ 2 + 3 * Δ) / z ^ 2` times it) and
    `norm_fderiv_…_le` (`Δ / z` times it). Measurability or continuity of each derivative in the
    boundary point (`measurable_deriv_…_left`, `measurable_deriv_deriv_…_left`,
    `continuous_fderiv_…_left`) and `integrable_deriv_…_mul` (the radial derivative times `f` is
    integrable over the boundary point when the propagator times `f` is).
  - Same file, sections A and B: `continuous_normalizedScalarBulkToBoundaryPropagator_left`,
    `eventually_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul` (near a bulk point `p` the
    propagator is at most `5 ^ Δ` times its value at `p`, for every boundary point; the continuity
    proof of the field now uses it), the same name with `eventually_radial_…` (for `s` near `z`,
    `z / 2 < s` and the bound at `(s, x)` against `(z, x)`; the two radial derivatives of the
    field use it) and
    `aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul` (`f` is
    measurable when the propagator times `f` is integrable).
  - `ScalarBulkField.lean`, section F, with integrability of the field's integrand at `(z, x)` as
    the only hypothesis on the boundary value: `hasDerivAt_scalarBulkField` (derivative
    `∫ y, deriv (fun s => K y (s, x)) z * φ₀ y`, with `K` the normalised propagator),
    `hasDerivAt_deriv_scalarBulkField` (the function is `deriv fun s => scalarBulkField Δ φ₀ (s, x)`,
    the derivative is the integral of `deriv (deriv …) z * φ₀ y`) and `hasFDerivAt_scalarBulkField`
    (derivative `∫ y, φ₀ y • fderiv ℝ (fun v => K y (z, v)) x`). These are the `h₁`, `h₂` that
    `laplaceBeltrami_eq` asks for.
- The Klein–Gordon equation of the field built from a boundary value, equations (9) and (13) of
  Freedman et al. Everything here is for `d/2 < Δ` and `z > 0`.
  - `ScalarBulkToBoundaryPropagator.lean`, section E:
    `hasFDerivAt_fderiv_scalarBulkToBoundaryPropagator_apply`, the derivative along the boundary of
    `fun v => fderiv ℝ (fun u => K (z, u)) v w` for a fixed direction `w`. The proof of
    `laplacian_scalarBulkToBoundaryPropagator` now uses it (same statement, shorter proof).
  - `NormalizedScalarBulkToBoundaryPropagator.lean`, section D: the same second derivative for the
    normalised propagator (`hasFDerivAt_fderiv_…_apply`), its bound `norm_fderiv_fderiv_…_apply_le`
    (`(4 * Δ ^ 2 + 6 * Δ) / z ^ 2 * ‖w‖` times the propagator), its continuity in the boundary
    point (`continuous_fderiv_fderiv_…_apply_left`). With the propagator times `f` integrable
    over the boundary point, so are the second radial derivative times `f`
    (`integrable_deriv_deriv_…_mul`), `f y • fderiv …` for the first and second derivatives along
    the boundary (`integrable_smul_fderiv_…`, `integrable_smul_fderiv_fderiv_…_apply`) and the flat
    Laplacian times `f` (`integrable_laplacian_…_mul`). Section A:
    `eventually_boundary_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul`, the `5 ^ Δ` bound
    for `v` near `x` at fixed `z`, beside the radial one. Section E:
    `laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_eq` (`laplaceBeltrami_eq` for the
    normalised propagator, with `deriv` and `Space.laplacian` left unevaluated) and
    `laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator` (eigenvalue
    `Δ (Δ − d) / radius²`), from which the `…_sub_mul_eq_zero` form is now proved.
  - `ScalarBulkField.lean`, section F, with integrability of the field's integrand at `(z, x)` as
    the only hypothesis on the boundary value: `hasFDerivAt_fderiv_scalarBulkField_apply` (the
    second derivative along the boundary, one direction fixed) and `laplacian_scalarBulkField`
    (the flat Laplacian of the field is the integral of the flat Laplacian of the normalised
    propagator times `φ₀`). New section G: `laplaceBeltrami_scalarBulkField_eq_integral` (the
    anti-de Sitter Laplacian of the field is the integral of the anti-de Sitter Laplacian of the
    normalised propagator times `φ₀`), `laplaceBeltrami_scalarBulkField` (eigenvalue
    `Δ (Δ − d) / radius²`) and `laplaceBeltrami_scalarBulkField_sub_mul_eq_zero`, the Klein–Gordon
    equation for `massSq * radius² = Δ (Δ − d)`.
- Supporting API: `SFinite A.volumeMeasure`, `measurable_scalarBulkToBoundaryPropagator`,
  `threePointWittenDiagramAtInfinity_eq` and `threePointWittenDiagram_eq` (use them to rewrite
  the diagrams as their integrals, not `rw` with the definitions), and in
  `Mathematics/ForMathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean` the integral
  of a product of two Gaussians with different centres.

## Notes

- `QFT/EuclideanAdS/BulkToBoundaryPropagator.lean` (another direction) defines
  `EuclideanAdS.bulkToBoundaryPropagator` for AdS₄ on `Space 4`. The general-dimension one is named
  `scalarBulkToBoundaryPropagator` to avoid the clash. The AdS₄ file now imports the
  general-dimension one and proves that the two agree at `d = 3` (see Done).
- A limit as a boundary point goes to infinity is a limit along `Bornology.cobounded (Space d)`;
  `tendsto_norm_cobounded_atTop` gives `‖y‖ → ∞` and, with `eventually_gt_atTop`, that `y` is
  eventually away from any given points. No dominated convergence was needed for the diagram: the
  conformal form relates it exactly to the diagram at infinity at finite `y 2`.
- `![y₀, y₁, y₂] i` is evaluated by `simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.cons_val]`.
- `measurePreserving_volumeMeasure_of_smul_map_volume` is the tool for invariance of the volume
  measure under a map that rescales Lebesgue measure by a constant. The inversion, whose Jacobian
  is not constant, goes through `lintegral_image_eq_lintegral_abs_det_fderiv_mul` instead. That
  lemma needs `IsAddHaarMeasure`, found only after `rw [Measure.volume_eq_prod]`.
- `ℝ × Space d` has the sup norm, not an inner product, so Mathlib's
  `EuclideanGeometry.hasFDerivAt_inversion` does not apply to the bulk inversion. Its derivative
  is written as `q⁻¹ • (id − (2/q) • φ.smulRight p)` and its determinant comes from
  `LinearMap.transvection.det`.
- `EuclideanGeometry.inversion` on `Space d` uses the torsor over `EuclideanSpace ℝ (Fin d)`;
  `ext j` and `simp only` with `Space.vadd_apply`, `Space.vsub_apply` turn it into coordinates.
- The dilation covariance of the propagator needs `0 ≤ z`, and the inversion covariance `0 < z`,
  so proofs about the diagram use `ae_volumeMeasure_pos` with `integral_congr_ae`.
- All diagram lemmas so far hold whether or not the integral converges (Lean's integral is zero
  when it diverges). This includes the conformal form.
- `Submodule.reflection_sub` gives a linear isometry taking one vector to another of the same
  norm; this is how the dependence on the unit vector `u` is removed, with no case on `d`.
- Products of real powers of distances: rewrite every power with `Real.rpow_def_of_pos`, push
  `Real.log` through, join the exponentials with `Real.exp_add` and finish with `ring`.
- Integrals of nonnegative integrands: work with lower Lebesgue integrals of `ENNReal.ofReal`,
  where Tonelli (`lintegral_lintegral_swap`) needs only measurability (`fun_prop`, after
  `simp only [Function.uncurry_def]`). To turn a real integral with a known positive value into
  a lower integral, use `ofReal_integral_eq_lintegral_ofReal` with integrability from
  `Integrable.of_integral_ne_zero`. `setIntegral_prod_mul` and `integral_comp_mul_left_Ioi` hold
  with no integrability hypothesis; give `setIntegral_prod_mul` its two functions explicitly.
- Real powers of a negative base can be negative, so nonnegativity of the Schwinger kernel and
  integrand needs `0 ≤ s`; restrict to `Ioi 0` before splitting `ENNReal.ofReal` of a product.
- A one-variable substitution in a lower integral: `lintegral_image_eq_lintegral_abs_deriv_mul`
  with `image_const_mul_Ioi_zero` does `t = s r` on `Ioi 0` in three lines; no separate lemma is
  needed.
- A real integral over a set with a known nonzero value gives integrability for free; the closed
  forms here are proved first as lower integrals, then `lintegral_ofReal_ne_top_iff_integrable`
  and `integral_eq_lintegral_of_nonneg_ae` give the `IntegrableOn` and `integral` versions.
- `field_simp` rewrites the arguments of `Real.Gamma` (`Δ − d/2` becomes `(2 Δ − d)/2`) and then
  fails to cancel them. Cancel Gamma factors by hand (`div_self`), or make sure both sides have the
  same arguments before calling it.
- Declaration and file names use American spelling (`normalized…`), as Mathlib's naming
  conventions ask; docstrings here keep British spelling.
- A lemma whose statement is only about the propagator goes in a file about the propagator, even
  when its proof uses the Schwinger kernel (hence the separate boundary-integral file).
- `Space.finrank_eq_dim` turns Mathlib's `finrank ℝ (Space d)` into `d`, and the volume on
  `Space d` is an additive Haar measure, so `Measure.integral_comp_smul` and
  `integral_add_left_eq_self` do the substitution `x = y + z • u` on the boundary.
- `exists_norm_eq (Space d) zero_le_one` gives a unit vector once `Nontrivial (Space d)` is known,
  which two distinct boundary points provide.
- Divergence: show a lower integral is `⊤` by bounding it below on `Ioo 0 1` or `Ioi 1` by a
  constant times a power (`setLIntegral_mono'`, `lintegral_mono_set`, `top_unique`), or through
  `lintegral_ofReal_ne_top_iff_integrable` and Mathlib's `integrableOn_Ioo_rpow_iff`,
  `integrableOn_Ioi_rpow_iff`.
- Integrability under a measure-preserving map of the bulk:
  `(MeasurePreserving.integrable_comp_emb _ _).symm.trans (integrable_congr _)`, with
  `integrable_const_mul_iff (IsUnit.mk0 _ _)` when the integrand picks up a constant factor.
  The embeddings are the ones used for the real integrals in `ThreePointWittenDiagramAtInfinity`.
- Divergence of a bulk integral without Schwinger parameters: bound the integrand below by a
  constant times a power of `z` on a region, with the two lower bounds on the propagator, and
  apply one of the two `lintegral_volumeMeasure_eq_top_of_…` criteria to `h.lintegral_lt_top.ne`.
  The cone criterion is proved with `lintegral_prod` on an indicator function;
  `Set.indicator_apply` on a ball needs `classical`.
- `Equiv.swap (0 : Fin 3) 2 1 = 1` is proved by `decide`; give it to `simpa` to evaluate
  `Δ ∘ Equiv.swap 0 2` at the index the swap leaves alone.
- To turn integrability into a finite lower integral of `Γ(Δ 0) Γ(Δ 1)` times the integrand, apply
  `lintegral_ofReal_ne_top_iff_integrable` to `h.const_mul _`; this matches the left side of
  `lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand`.
- Domination for an integral over the boundary point with the bulk point as parameter:
  `continuousAt_scalarBulkField` bounds the integrand at bulk points near `p` by `5 ^ Δ` times its
  norm at `p`, through `eventually_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul`. There the
  constant of `…_le_rpow_mul` is continuous in the second bulk point and equals `4` when the two
  coincide, so it is eventually below `5` (`ContinuousAt.eventually` with `eventually_lt_nhds`).
  Measurability of the integrand near `p` comes from `…_mul_iff`, so no measurability of the
  boundary value is assumed.
- Differentiating under the integral over the boundary point:
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` and
  `hasFDerivAt_integral_of_dominated_of_fderiv_le` (import
  `Mathlib.Analysis.Calculus.ParametricIntegral`) need `(F := …) (F' := …)` given explicitly. The
  radial neighbourhood is `{s | z / 2 < s ∧ ∀ y, K y (s, x) ≤ 5 ^ Δ * K y (z, x)}`, given directly
  by `eventually_radial_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul` (an `∀ᶠ` statement is
  accepted where `_ ∈ 𝓝 z` is asked for). Along the boundary it is given by
  `eventually_boundary_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul`. The bound is a
  constant times the norm of the field's integrand at `(z, x)`. State a second derivative as
  `HasDerivAt (deriv fun s => …)` and use `HasDerivAt.congr_of_eventuallyEq`, since `deriv` has
  its explicit form only at `s > 0`.
- `innerSL ℝ` has type `Space d →L⋆[ℝ] Space d →L[ℝ] ℝ`, so `c • innerSL ℝ` cannot be subtracted
  from a `→L[ℝ]` map without a cast. A second derivative along the boundary is easier one direction
  at a time, with values in `Space d →L[ℝ] ℝ`.
- Inequalities with `(z ^ 2 + ‖x - y‖ ^ 2)⁻¹`: give `nlinarith` the facts
  `z * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ ≤ z⁻¹` and `0 < z * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹`, and keep powers of
  `z⁻¹` as `z⁻¹ ^ 2` (`inv_pow`), not `(z ^ 2)⁻¹`.
- Applying a sum, difference or multiple of continuous linear maps to a vector: `simp only` with
  the root lemmas `add_apply`, `sub_apply`, `smul_apply` (there is no `ContinuousLinearMap.add_apply`
  in this Mathlib) and `innerSL_apply_apply`.
- An integral of continuous linear maps applied to a vector: `ContinuousLinearMap.integral_apply`
  needs integrability of the maps, here `integrable_smul_fderiv_…`; integrability of the values
  then follows by `Integrable.apply_continuousLinearMap`. A second derivative in the basis
  directions is turned into `Space.deriv i (Space.deriv i f) x` by
  `rw [Space.deriv_eq, Space.deriv_eq_fderiv_fun]`.
- `integral_add` with `(h₁.add h₂).const_mul _` as a hypothesis does not rewrite, because the
  integrand is then a sum of functions. Use it as a term with `.trans`, then `integral_add'`.
- The AdS₄ `bulkToBoundaryPropagator` belongs to the direction on Witten diagrams and flat-space
  Feynman integrals. Its covariance under the conformal maps of the boundary is one rewrite away
  through `bulkToBoundaryPropagator_eq_scalarBulkToBoundaryPropagator`, if that direction needs it.

## What is left

Nothing. The direction is marked finished in `Status`. Its targets are all in the library: the
propagator and its Klein–Gordon equation, the three-point diagram, its conformal dependence on the
separations, and the coefficient in Gamma functions with the exact range of scaling dimensions
where the integral converges. Beyond them the library has the three-point function with the
coupling, sign and normalised propagators, the delta-function limit of the normalised propagator,
the operator at infinity as a limit, and the field built from a boundary value with its
convergence, linearity, continuity, derivatives and Klein–Gordon equation.
