# Evidence: rotation curves and the simple interpolating function in MOND

The Lean shows three things about Milgrom's modified Newtonian dynamics (MOND) of a test body
around a point mass `M`.

1. On a circular orbit in the deep-MOND regime, where `μ(a/a₀) = a/a₀`, the speed `v` obeys
   `v⁴ = G M a₀`. It is the same at every radius.
2. On a circular orbit with `μ = 1`, the speed obeys `v² = G M / r`.
3. For `μ(x) = x / (1 + x)` and every `a_N > 0`, the equation `μ(a/a₀) a = a_N` has exactly one
   positive solution, `a = (a_N + √(a_N² + 4 a_N a₀)) / 2`.

The declarations are in the folder `PhyslibFrontier/Cosmology/ModifiedNewtonianDynamics/`, in the
namespace `Cosmology.ModifiedNewtonianDynamics`.

## Setup

`ModifiedNewtonianDynamics` holds the constants `G > 0`, `M > 0`, `a₀ > 0` and the interpolating
function `μ`, any function from the real numbers to the real numbers.

- `MilgromLaw` : the law `μ(‖a‖/a₀) a = a_N`. It is stated for vectors and for real numbers.
- `milgromLaw_iff_of_pos` : for a real number `a > 0` it is the question's equation
  `μ(a/a₀) a = a_N`.
- `IsNewtonianRegime` : an acceleration `a` is in the Newtonian regime when `μ(‖a‖/a₀) = 1`.
- `IsDeepMONDRegime` : it is in the deep-MOND regime when `μ(‖a‖/a₀) = ‖a‖/a₀`.
- `newtonianAcceleration` : `a_N = -(G M / ‖x‖³) x` at the position `x` relative to the point mass.
- `norm_newtonianAcceleration` : its magnitude is `G M / ‖x‖²`, as in the question.

## Circular orbits

`IsCircularOrbit` says that a trajectory `x(t)` is a circular orbit of radius `r`. It assumes that
`r > 0`, that `x` is twice continuously differentiable, that `‖x(t)‖ = r` at all times, and that
the acceleration `d²x/dt²` obeys Milgrom's law with the Newtonian acceleration at `x(t)`. The
trajectory is in any real inner product space, which includes three-dimensional space. Neither a
constant speed nor the formula `a = v²/r` is assumed.

Every circular orbit has the following properties, at every time and for every `μ`. The speed is
`v = ‖dx/dt‖` and `a = ‖d²x/dt²‖`.

- `IsCircularOrbit.inner_deriv` : the velocity is perpendicular to the position.
- `IsCircularOrbit.norm_deriv_deriv` : `a = v² / r`.
- `IsCircularOrbit.interpolatingFunction_mul_norm_deriv_sq` : `μ(a/a₀) v² = G M / r`.

The next lemmas assume that the acceleration of the body is in one of the two regimes.

- `IsCircularOrbit.norm_deriv_pow_four_of_isDeepMONDRegime` : if `μ(a/a₀) = a/a₀`, then
  `v⁴ = G M a₀`. The radius does not appear.
- `IsCircularOrbit.norm_deriv_eq_of_isDeepMONDRegime` : two circular orbits of radii `r` and `r'`
  around the same point mass, both in this regime, have the same speed.
- `IsCircularOrbit.norm_deriv_sq_of_isNewtonianRegime` : if `μ(a/a₀) = 1`, then `v² = G M / r`.

The question describes the regimes as `μ(x) = x` and `μ(x) = 1`. An interpolating function that is
`x` everywhere, or `1` everywhere, satisfies the assumption at every acceleration. So the lemmas
cover the question's case. They also cover a `μ` that takes these values only at the acceleration
of the orbit.

## The simple interpolating function

- `simpleInterpolatingFunction` : `μ(x) = x / (1 + x)`.
- `milgromLaw_simpleInterpolatingFunction_iff_sq` : for `a > 0`, Milgrom's law with this `μ` is
  `a² = a_N (a + a₀)`.
- `pos_and_milgromLaw_simpleInterpolatingFunction_iff` : assume `a_N > 0`. A real number `a` is
  positive and solves Milgrom's law with this `μ` exactly when
  `a = (a_N + √(a_N² + 4 a_N a₀)) / 2`.

The last statement is an equivalence. It says that the formula is a positive solution, and that
there is no other.

## What is not shown

The results on orbits hold for every circular orbit. The Lean does not construct one. It treats the
two regimes exactly, and does not bound the error when `μ(x)` is only close to `x` or to `1`. The
question asks for neither.

## References

- B. Famaey and S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational Phenomenology and
  Relativistic Extensions*, https://arxiv.org/abs/1112.3960. Section 5.1 has Milgrom's law
  (equation 7), the two limits of `μ` (equation 8) and `v⁴ = G M a₀` (equations 5 and 6).
  Section 6.2 has the simple interpolating function (equation 42) and the solution for the
  acceleration (equation 43).
