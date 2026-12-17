# Evidence: how do you make a room temperature and room pressure superconductor?

There is no `Challenge.lean` and no `Solution.lean`. The goal is not solved, and no Lean says
anything about which material is superconducting at room temperature and pressure.

What exists is the electromagnetic theory of superconductivity in the London model: the two
properties that make a material a superconductor, zero resistance and the Meissner effect. A
room-temperature superconductor must show both, so this is part of "the theory of
superconductors" that the goal says is needed.

## What the Lean shows

The declarations are in the folder `PhyslibFrontier/Electromagnetism/LondonSuperconductor/`. The
superconductor and Λ are in `Basic.lean`, and λ_L is in `PenetrationDepth.lean`. The London
equations are in `FirstLondonEquation.lean` and `SecondLondonEquation.lean`. Zero resistance is in
`ZeroResistance.lean`, and the Meissner effect in `MeissnerEffect.lean`.

The structure is `Electromagnetism.LondonSuperconductor`, and the other declarations are in the
namespace of that name. Fields are Physlib's: E and B come from an `ElectromagneticPotential 3`,
the current density J from a `LorentzCurrentDensity 3`, and μ₀ is the permeability of a
`FreeSpace`, in SI-type conventions where Ampère's law reads ∇ × B = μ₀ J + μ₀ε₀ ∂E/∂t.

**The model.** `LondonSuperconductor` holds the number density n > 0, charge q ≠ 0 and mass
m > 0 of the superconducting charge carriers (electrons, or Cooper pairs with q = −2e, m = 2mₑ).

- `londonParameter`: Λ = m / (n q²); `londonParameter_pos`: Λ > 0.
- `penetrationDepth`: λ_L = √(Λ/μ₀) = √(m / (μ₀ n q²)); `penetrationDepth_pos`: λ_L > 0;
  `penetrationDepth_sq`: λ_L² = Λ/μ₀.
- `FirstLondonEquation`: Λ ∂J/∂t = E at every time and point.
- `SecondLondonEquation`: Λ ∇ × J = −B at every time.

**Zero resistance.** `electricField_eq_zero_of_firstLondonEquation`: if the first London
equation holds and ∂J/∂t = 0 at (t, x), then E(t, x) = 0. A steady supercurrent flows with no
electric field driving it.

**The Meissner effect.** The next three results assume: the potential solves Maxwell's
equations in free space with J as source (`IsExtrema 𝓕 V J`); V and J are smooth; the second
London equation holds; and at time t the electric field is static, ∂E/∂t = 0 everywhere.

- `curl_curl_magneticField_eq`: ∇ × (∇ × B) = −(μ₀/Λ) B.
- `laplacianVec_magneticField_eq`: ∇²B = (1/λ_L²) B, the London screening equation. Here ∇² is
  the vector Laplacian, written `Δᵥ` in the Lean, which acts on each Cartesian component.
- `magneticField_eq_zero_of_uniform`: if B(t, x) = B₀ for every x, then B₀ = 0.

The screening equation is the standard statement that a magnetic field is screened over the
distance λ_L inside a superconductor (for a field parallel to a flat surface its bounded solution
is B₀ e^{−x/λ_L}). The last result says a superconductor cannot hold a nonzero uniform field, in
contrast with a perfect conductor, which only obeys the first London equation and can keep any
static field frozen in.

**Assumptions to be aware of.** Physlib's Maxwell equations hold on all of space, so the results
describe a superconductor filling space; the boundary of a sample and the field outside it are
not modelled. J is the whole current, so normal (non-superconducting) electrons are neglected.
This is exact at zero temperature. It also holds when the supercurrent is steady, because then
E = 0 and no normal current flows. The density n is an input of the London model; nothing here
computes it, or its dependence on temperature.

## What is not shown

- The exponential decay B₀ e^{−x/λ_L} of a field into a sample with a surface.
- Any microscopic theory of superconductivity (BCS, Eliashberg, or others), so nothing about the
  critical temperature T_c or how it depends on a material.
- Anything about real materials, pressure, or what can be made in a lab.

## References

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley (1999), section 12.9, pp. 603–604:
  the London equations, the screening equation and the penetration depth.
- F. London, H. London, *The electromagnetic equations of the supraconductor*,
  Proc. R. Soc. Lond. A 149, 71 (1935): the original London equations.
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed., Dover (2004), Chapter 1: the London
  equations with the parameter Λ = m/(n q²).
