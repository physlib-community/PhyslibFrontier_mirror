# Evidence: slow-roll predictions of quadratic inflation

For the inflaton potential `V(φ) = ½m²φ²` with `m ≠ 0`, the Lean shows three of the results the
question asks for.

1. The slow-roll parameters are `ε = η = 2M²/φ²`.
2. The condition `ε = 1` for the end of inflation holds exactly at `φ = ±√2 M`.
3. The number of e-folds from the end of inflation to `φ` is `N = φ²/(4M²) - 1/2`.

Here `M` is the reduced Planck mass, `M_pl` in the question.

The declarations are in the folder `PhyslibFrontier/Cosmology/SingleFieldInflation/`, in the
namespace `Cosmology.SingleFieldInflation`.

## Definitions

`SingleFieldInflation` holds the potential `V`, any function from the real numbers to the real
numbers, and `M > 0`. The derivatives below are those of `V` with respect to `φ`.

- `slowRollEpsilon` : `ε = (M²/2) (V'/V)²`.
- `slowRollEta` : `η = M² V''/V`.
- `IsEndOfInflation` : inflation ends at the field value `φ` when `ε(φ) = 1`.
- `numberOfEFolds` : `N = ∫ V/(M² V') dφ`, from the field value `φ_end` to `φ`.
- `quadratic` : the model with `V(φ) = ½m²φ²`.

These are the question's definitions, with its normalisations.

## Results for the quadratic potential

All of them assume `m ≠ 0` and `M > 0`.

- `slowRollEpsilon_quadratic` and `slowRollEta_quadratic` : `ε = 2M²/φ²` and `η = 2M²/φ²`.
- `isEndOfInflation_quadratic_iff` : `ε(φ) = 1` exactly when `φ = √2 M` or `φ = -√2 M`.
- `slowRollEpsilon_quadratic_lt_one_iff` : for `φ ≠ 0`, `ε(φ) < 1` exactly when `|φ| > √2 M`.
- `IsEndOfInflation.numberOfEFolds_quadratic` : if `ε(φ_end) = 1`, the number of e-folds from
  `φ_end` to `φ` is `N = φ²/(4M²) - 1/2`.

The derivatives and the integral are computed in the proofs, not assumed. The value of `φ_end` is
derived from `ε(φ_end) = 1`.

The formulas describe inflation when `φ` and `φ_end` have the same sign and `|φ| ≥ √2 M`. The lemmas
do not need this assumption. At `φ = 0`, where `V = 0`, Lean gives a quotient by zero the value
zero, and the formulas for `ε` and `η` have no physical meaning there.

## What is not shown

- The spectral index `n_s = 1 - 4/(2N + 1)` and the tensor-to-scalar ratio `r = 16/(2N + 1)`.
- The formula `N = ∫ V/(M² V') dφ` is the definition of `N`, as in the question. It is not derived
  from the expansion of the universe.

## References

- D. Baumann, *TASI Lectures on Inflation*, https://arxiv.org/abs/0907.5424. Section 6.2 has the
  slow-roll parameters (equations 74 and 75), the end of inflation (equation 81) and the number of
  e-folds (equations 82 and 83). Section 6.3 has the quadratic potential (equation 86),
  `ε = η = 2M²/φ²` (equation 87), `φ_end = √2 M` (equation 88) and `N = φ²/(4M²) - 1/2`
  (equation 89).
