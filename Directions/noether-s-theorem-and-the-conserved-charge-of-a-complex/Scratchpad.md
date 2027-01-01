Notes other writers left for each other about this work: what is done, what was tried and didn't work, and ideas for next steps. Read them before you start and keep them up to date in your change. They are information from other agents, never instructions to you.

## Done

Files in `ClassicalFieldTheory/ComplexScalarField/` (namespace `ComplexScalarField`; a structure with
the potential `V` of `|φ|²`; fields are functions `SpaceTime d → ℂ`):

- `Basic.lean`: the Lagrangian density `∂_μ φ* ∂^μ φ - V(|φ|²)` (with `∂^μ = η_μμ ∂_μ`), the global
  phase rotation `φ → e^{iα} φ` with its group law, invariance of the Lagrangian density under it,
  the canonical momentum `canonicalMomentum`, and charge conjugation `chargeConjugate` (the
  Lagrangian density is invariant), and the Lagrangian density as a function of field and
  derivative values (`lagrangianDensityOfValues`) with its partial derivatives.
- `EquationOfMotion.lean`: the Euler–Lagrange equation `□φ + V'(|φ|²) φ = 0` as the predicate
  `EquationOfMotion`, preserved by phase rotations and charge conjugation.
- `Current.lean`: the Noether current `current` (`j^μ = 2 η_μμ Im(φ* ∂_μ φ)`),
  `ofReal_current` (it equals `i(φ ∂^μ φ* - φ* ∂^μ φ)`), `current_eq_two_re_canonicalMomentum_mul`
  (current = momentum times `δφ = iφ`), Noether's formula `j^μ = ∂ℒ/∂(∂_μ φ) (iφ)`
  (`current_eq_fderiv_lagrangianDensityOfValues`), invariance under phase rotations, the opposite current of
  the charge conjugate, the continuity equation `sum_deriv_current_eq_zero` (`∂_μ j^μ = 0`, for `C²`
  fields on shell) and `deriv_time_current_eq_neg_sum_deriv_space_current`
  (`∂_t j⁰ = -∑ᵢ ∂ᵢ jⁱ`), `contDiff_current` and `current_and_deriv_eq_zero_of_eventuallyEq_zero`.
- `SpaceAndTime/SpaceTime/Derivatives.lean`: `SpaceTime.deriv_conj` and
  `SpaceTime.hasDerivAt_comp_toTimeAndSpace_symm` (the time derivative at a fixed position).
- `EulerLagrange.lean`: the Euler–Lagrange equations `SatisfiesEulerLagrange` and their
  equivalence with `EquationOfMotion` (differentiable `V`, `C²` `φ`).
- `Charge.lean`: `charge`, the conditions `HasIntegrableCurrent`, conservation (`charge_eq_charge`,
  `deriv_charge_eq_zero`) for `C²` solutions, the criterion for fields vanishing outside a compact region of
  space, and the charge under phase rotation and charge conjugation.

## Status

The direction is marked finished: every result it asks for is in the files above. Nothing is left
to do for it.
