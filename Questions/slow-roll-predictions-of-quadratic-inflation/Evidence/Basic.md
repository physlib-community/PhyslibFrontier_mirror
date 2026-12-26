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

## Spectral index and tensor-to-scalar ratio

For any potential, `spectralIndex` and `tensorToScalarRatio` are the question's

$$
n_s=1-6\epsilon+2\eta,
\qquad
r=16\epsilon.
$$

Assume that inflation ends at $\phi_{\rm end}$, which is `IsEndOfInflation`, and let $N$ be
`numberOfEFolds` from $\phi_{\rm end}$ to $\phi$. For the quadratic potential,
`IsEndOfInflation.slowRollEpsilon_quadratic_eq_numberOfEFolds` gives $\epsilon=1/(2N+1)$ at $\phi$.
Then `IsEndOfInflation.spectralIndex_quadratic` and
`IsEndOfInflation.tensorToScalarRatio_quadratic` respectively give

$$
n_s=1-\frac{4}{2N+1},
\qquad
r=\frac{16}{2N+1}.
$$

Eliminating $N$, `spectralIndex_quadratic_eq_tensorToScalarRatio` gives $n_s=1-r/4$ at every
$\phi$. This last identity needs no assumption on $\phi_{\rm end}$.

## Why this captures the question

The definitions of $\epsilon$, $\eta$, $N$, $n_s$ and $r$ are the question's formulas. The proofs
compute the derivatives of $V$ and the integral for $N$, and derive $\phi_{\rm end}$ from
$\epsilon(\phi_{\rm end})=1$. In the formulas for $n_s$ and $r$, $N$ is the integral itself and not
a free variable.

The formulas describe inflation when $\phi$ and $\phi_{\rm end}$ have the same sign and
$|\phi|\ge\sqrt{2}M$. The lemmas do not need this assumption. At $\phi=0$ the formulas for $n_s$
and $r$ have no physical meaning, as for $\epsilon$ and $\eta$.

## What is not shown

- The formulas `n_s = 1 - 6ε + 2η` and `r = 16ε` are the definitions of `n_s` and `r`, as in the
  question. They are not derived from the quantum fluctuations of the inflaton and the metric.
- The formula `N = ∫ V/(M² V') dφ` is the definition of `N`, as in the question. It is not derived
  from the expansion of the universe.

## References

- D. Baumann, *TASI Lectures on Inflation*, https://arxiv.org/abs/0907.5424. The links below go to
  each section in arXiv's HTML version.
  - [Section 6.2](https://ar5iv.labs.arxiv.org/html/0907.5424#S6.SS2) has the slow-roll parameters
    (equations 74 and 75), the end of inflation (equation 81) and the number of e-folds (equations
    82 and 83).
  - [Section 6.3](https://ar5iv.labs.arxiv.org/html/0907.5424#S6.SS3) has the quadratic potential
    (equation 86), `ε = η = 2M²/φ²` (equation 87), `φ_end = √2 M` (equation 88) and
    `N = φ²/(4M²) - 1/2` (equation 89).
  - [Section 13](https://ar5iv.labs.arxiv.org/html/0907.5424#S13) has `r = 16ε` (equation 225).
  - [Section 13.1](https://ar5iv.labs.arxiv.org/html/0907.5424#S13.SS1) has
    `n_s - 1 = 2η_H - 4ε_H` (equation 232), with the slow-roll parameters `ε_H` and `η_H` of the
    Hubble rate.
  - [Section 13.2](https://ar5iv.labs.arxiv.org/html/0907.5424#S13.SS2) has `ε_H = ε` and
    `η_H = η - ε` in the slow-roll approximation (equation 234). With equation 232 this gives the
    question's `n_s = 1 - 6ε + 2η`.
