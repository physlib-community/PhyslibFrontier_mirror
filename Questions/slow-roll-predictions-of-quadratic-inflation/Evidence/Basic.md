# Evidence: slow-roll predictions of quadratic inflation

`Cosmology.SingleFieldInflation` specifies a potential $V: \mathbb R \to \mathbb R$ and a
positive reduced Planck mass $M=M_{\rm pl}$. In this namespace, `quadratic` sets
$V(\phi)=\tfrac12 m^2\phi^2$. The results below assume $m\ne 0$.

## Slow-roll parameters

With primes denoting derivatives with respect to the field, `slowRollEpsilon` and `slowRollEta`
use the question's potential slow-roll conventions. For the quadratic potential,
`slowRollEpsilon_quadratic` and `slowRollEta_quadratic` respectively give

$$
\epsilon=\frac{M^2}{2}\left(\frac{V'}{V}\right)^2=\frac{2M^2}{\phi^2},
\qquad
\eta=M^2\frac{V''}{V}=\frac{2M^2}{\phi^2}.
$$

Both identities hold for every real field value in Lean. At $\phi=0$ the potential vanishes,
so the ratios have no physical meaning there. Lean assigns zero to division by zero.

For **nonzero** $\phi$, `slowRollEpsilon_quadratic_lt_one_iff` gives
$\epsilon(\phi)<1$ exactly when $|\phi|>\sqrt{2}M$.

## End of inflation and e-folds

`IsEndOfInflation` means $\epsilon(\phi_{\rm end})=1$.
By `isEndOfInflation_quadratic_iff` this holds exactly at $\phi_{\rm end}=\pm\sqrt{2}M$.
For either endpoint and any real $\phi$, `IsEndOfInflation.numberOfEFolds_quadratic`
evaluates the integral defining `numberOfEFolds`:

$$
N=\int_{\phi_{\rm end}}^{\phi}\frac{V(x)}{M^2 V'(x)}\,dx
=\frac{\phi^2}{4M^2}-\frac12.
$$

The integral identity requires no sign or ordering assumption on the two field values.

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
