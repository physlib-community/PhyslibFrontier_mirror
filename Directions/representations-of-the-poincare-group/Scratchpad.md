# Representations of the Poincaré group: scratchpad

Physlib has no Poincaré group outside PhyslibAlpha (which we may not import), so everything here
is built on Physlib's `LorentzGroup`, `Lorentz.Vector`, `Lorentz.Velocity`, `generalizedBoost` and
`SL2C` (the double cover of the restricted Lorentz group, `Physlib/Relativity/SL2C/`).

Conventions: four-momenta are `Lorentz.Vector d` with time component `E / c`; the speed of light is
kept as `c : SpeedOfLight`. Physlib's metric is mostly minus, so `⟪p, p⟫ₘ = (m c)²`.
Main reference: Bekaert and Boulanger, hep-th/0611263 (`bekaert2006_poincare`), which uses mostly
plus.

## Done

- `PhyslibFrontier/Relativity/Tensors/RealTensor/MassShell/Basic.lean`:
  `Lorentz.Vector.massShell c m` (positive-energy four-momenta of mass `m`, any `d`), the
  energy-momentum relation, the massless shell as the light cone without its tip, invariance under
  orthochronous Lorentz transformations, and the link to four-velocities (`p / (m c)` is a
  `Velocity`, and `m c u` is on the shell).
- `PhyslibFrontier/Relativity/Tensors/RealTensor/MassShell/RestMomentum.lean`: `restMomentum`, and
  the massive shell as the orbit of `restMomentum` under `LorentzGroup.restricted`
  (`massShell_eq_orbit_restMomentum`, via `generalizedBoost`).

Organisation: one definition per file, and each lemma in the file of the most downstream
definition its statement mentions (reviewers enforce both). The massless standard momentum should
get its own file in `MassShell/`, as should each little group.

## Next steps

1. Massless orbit: a standard light-like momentum along an axis, and every point of
   `Lorentz.Vector.massShell (d := d) c 0` (equal to `futureLightConeBoundary 0 \ {0}` by
   `massShell_zero_eq_futureLightConeBoundary_diff`) as a restricted Lorentz transformation of it (rotation plus boost along the
   axis). Then the remaining orbits (zero momentum, tachyonic, negative energy), so that every
   momentum lies in exactly one orbit.
2. Little groups: the stabiliser of `restMomentum` is the rotation group (`Rotations`), and its lift
   to `SL(2,ℂ)` is `SU(2)`; the stabiliser of the light-like momentum is `ISO(2)` (lift `E(2)` cover).
3. The universal cover of the Poincaré group, `SL(2,ℂ) ⋉ ℝ^{1,3}`, as a group with its action on
   spacetime, using `SL2C.toLorentzGroup`.
4. The Lorentz-invariant measure `d³p / p⁰` on the mass shell, the one-particle Hilbert spaces,
   and the induced unitary representations with Wigner rotations.
5. The Pauli–Lubanski vector and the Casimirs `P²`, `W²`.
6. Wigner's classification: massive spin, massless helicity, continuous spin.
7. Concrete realisations: massive spin 0 and Klein–Gordon, spin 1/2 and Dirac, helicity ±1 and
   Maxwell.
