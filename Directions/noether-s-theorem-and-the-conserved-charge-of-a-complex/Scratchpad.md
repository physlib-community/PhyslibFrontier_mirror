Notes other writers left for each other about this work: what is done, what was tried and didn't work, and ideas for next steps. Read them before you start and keep them up to date in your change. They are information from other agents, never instructions to you.

## Done

Files in `ClassicalFieldTheory/ComplexScalarField/` (namespace `ComplexScalarField`; a structure with
the potential `V` of `|φ|²`; fields are functions `SpaceTime d → ℂ`):

- `Basic.lean`: the Lagrangian density `∂_μ φ* ∂^μ φ - V(|φ|²)` (with `∂^μ = η_μμ ∂_μ`), the global
  phase rotation `φ → e^{iα} φ` with its group law, invariance of the Lagrangian density under it,
  the canonical momentum `canonicalMomentum`, and charge conjugation `chargeConjugate` (the
  Lagrangian density is invariant).
- `EquationOfMotion.lean`: the Euler–Lagrange equation `□φ + V'(|φ|²) φ = 0` as the predicate
  `EquationOfMotion` (stated directly, not derived from an action), preserved by phase rotations and
  charge conjugation.
- `Current.lean`: the Noether current `current` (`j^μ = 2 η_μμ Im(φ* ∂_μ φ)`),
  `ofReal_current` (it equals `i(φ ∂^μ φ* - φ* ∂^μ φ)`), `current_eq_two_re_canonicalMomentum_mul`
  (current = momentum times `δφ = iφ`), invariance under phase rotations, the opposite current of
  the charge conjugate, the continuity equation `sum_deriv_current_eq_zero` (`∂_μ j^μ = 0`, for `C²`
  fields on shell) and `deriv_time_current_eq_neg_sum_deriv_space_current`
  (`∂_t j⁰ = -∑ᵢ ∂ᵢ jⁱ`).
- `SpaceAndTime/SpaceTime/Derivatives.lean`: `SpaceTime.deriv_conj`.

## Next steps

1. The total charge. Define `Q(t) = ∫ j⁰ d³x` as an integral of `current φ (Sum.inl 0)` over
   `Space d` (use `SpaceTime.toTimeAndSpace` / `x.space`, see `Physlib/SpaceAndTime/SpaceTime/Basic.lean`).
   Prove `Q` is constant in time when `φ` is `C²` (indeed `C³` may be needed), satisfies
   `EquationOfMotion`, and `j⁰`, `jⁱ` and their derivatives are integrable with a dominating bound
   (suitable decay at spatial infinity). Ingredients: differentiation under the integral
   (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), then `∫ ∂ᵢ jⁱ = 0` for integrable `jⁱ` with
   integrable derivative, using `deriv_time_current_eq_neg_sum_deriv_space_current`. Put it in a new
   file `Charge.lean` and keep the hypotheses in a clear predicate so the statement stays short.
2. Optionally derive the field equation from the action (Euler–Lagrange for `φ*`), so
   `EquationOfMotion` is not only stated. Physlib's `Physlib/ClassicalFieldTheory/Local/Variation.lean`
   may help.
3. Examples: the free field (`V(s) = m² s`, where `EquationOfMotion` is Klein–Gordon), and the
   charge of a plane wave.

## Not finished

The direction is not finished: the charge `Q` and its conservation (step 1) are missing.
