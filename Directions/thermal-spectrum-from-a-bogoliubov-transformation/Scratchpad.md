# Scratchpad

The direction is finished. Where each part of it is:

- The mode `a`, `a†` and its vacuum: `PhyslibFrontier/QFT/BosonicMode/Basic.lean`.
- `b = α a + β a†`, `[b, b†] = 1`, `⟨0| b† b |0⟩ = |β|²` and the Planck distribution:
  `PhyslibFrontier/QFT/BosonicMode/BogoliubovTransformation.lean`.
- A mode with a vacuum (the harmonic oscillator):
  `PhyslibFrontier/QuantumMechanics/HarmonicOscillator/BosonicMode.lean`.

The Bogoliubov transformations of `WeylSystem.IsQuasiFree` are symplectic maps of the phase space
of many oscillators. The direction does not ask to relate them to the single-mode coefficients.
