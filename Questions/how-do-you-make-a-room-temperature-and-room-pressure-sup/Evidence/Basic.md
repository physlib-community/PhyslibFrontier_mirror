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
equations are in `FirstLondonEquation.lean` and `SecondLondonEquation.lean`, with the results
that, given the first, the second holds at all times if it holds at one time, and that the first
does not imply the second. Zero resistance is in
`ZeroResistance.lean`, and the Meissner effect, including the decay of the field and the screening
current below a flat surface, in `MeissnerEffect.lean`.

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

**A perfect conductor conserves Λ ∇ × J + B; the second London equation sets it to zero.**
These results assume only the first London equation at every time and point, with V and J smooth; Maxwell's
equations with J as source are not used. They follow from Faraday's law ∇ × E = −∂B/∂t
(Physlib's `ThreeDimension.faradayLaw`, which holds for any smooth potential).

- `time_deriv_londonParameter_smul_curl_currentDensity_add_magneticField_eq_zero` (in
  `FirstLondonEquation.lean`): ∂/∂t (Λ ∇ × J + B)(t, x) = 0 at every t and x. It is the curl of
  the first London equation, Λ ∂(∇ × J)/∂t = ∇ × E, with Faraday's law on the right.
- `londonParameter_smul_curl_currentDensity_add_magneticField_eq`: hence
  (Λ ∇ × J + B)(t, x) = (Λ ∇ × J + B)(t₀, x) for all times t, t₀ and every x. In a material with
  only zero resistance (a perfect conductor) this combination stays frozen at its initial value.
  B by itself can change, together with ∇ × J.
- `secondLondonEquation_iff_of_firstLondonEquation` (in `SecondLondonEquation.lean`): given the
  first London equation, the second London equation Λ ∇ × J = −B holds at every time if and only
  if it holds at one time t₀.
- Supporting smoothness results: `londonParameter_smul_curl_currentDensity_add_magneticField_differentiable_time`
  (in `Basic.lean`: Λ ∇ × J + B is differentiable in time at each point), from
  `ElectromagneticPotential.magneticField_differentiable_time` (B is, for a twice differentiable
  potential) and `LorentzCurrentDensity.curl_currentDensity_differentiable_time` (∇ × J is, for a
  twice differentiable current).

So, under the first equation, the second London equation is a condition on the state that the
dynamics preserves. It picks out, among the states allowed by zero resistance, the one where the
conserved quantity Λ ∇ × J + B is zero. This is the London brothers' argument for the second
equation (Tinkham, ch. 1, section 1.2).

**Zero resistance does not imply the Meissner effect.** The first London equation allows states
that the second forbids. These results are in section C of `FirstLondonEquation.lean` (the first
London equation holds) and section C of `SecondLondonEquation.lean` (the rest). They use
Physlib's potential `ElectromagneticPotential.constantEB c E₀ B₀`, which has the uniform electric
field E₀ and a uniform magnetic field given as an antisymmetric 3 × 3 matrix B₀. The results take
E₀ = 0 and J = 0.

- `ElectromagneticPotential.constantEB_magneticField` (in
  `PhyslibFrontier/Electromagnetism/Vacuum/Constant.lean`): the magnetic field of this potential
  is uniform, with components Bᵢ = −B₀(i+1, i+2), indices modulo 3.
  `ElectromagneticPotential.constantEB_magneticField_ne_zero`: B ≠ 0 at every point when B₀ ≠ 0.
- `firstLondonEquation_constantEB_zero`: E = 0 and J = 0 obey the first London equation, for any
  uniform B.
- `not_secondLondonEquation_constantEB_zero`: if B₀ ≠ 0, they do not obey the second, since
  Λ ∇ × J = 0 but −B ≠ 0.
- `exists_firstLondonEquation_not_secondLondonEquation`: for every free space and every London
  superconductor, there are a smooth potential V and a smooth current J that solve Maxwell's
  equations (`IsExtrema 𝓕 V J`, here via Physlib's `constantEB_isExtrema`) and obey the first
  London equation but not the second.

Physically, this is a perfect conductor filling all of space that became perfectly conducting
while a uniform field was applied: the field stays frozen in it, with no current. A superconductor
would expel it (compare `magneticField_eq_zero_of_uniform` below). This is the distinction
Jackson draws on p. 603: a superconductor is perfectly diamagnetic, not only a perfect conductor.

**The Meissner effect.** The results below assume: the potential solves Maxwell's equations in
free space with J as source (`IsExtrema 𝓕 V J`); V and J are smooth; and at time t the electric
field is static, ∂E/∂t = 0 everywhere.

- `curl_curl_magneticField_apply_eq`: at a point x where the second London equation holds,
  (∇ × (∇ × B))(x) = −(μ₀/Λ) B(x).
- `laplacianVec_magneticField_apply_eq`: at such a point, ∇²B(x) = (1/λ_L²) B(x), the London
  screening equation. Here ∇² is the vector Laplacian, written `Δᵥ` in the Lean, which acts on
  each Cartesian component.
- `curl_curl_magneticField_eq`, `laplacianVec_magneticField_eq`: the same at every point, when
  the second London equation holds everywhere.
- `magneticField_eq_zero_of_uniform`: if the second London equation holds everywhere and
  B(t, x) = B₀ for every x, then B₀ = 0. A superconductor cannot hold a nonzero uniform field, in
  contrast with a perfect conductor, which only obeys the first London equation and keeps
  Λ ∇ × J + B fixed in time (see above), at whatever value it had at the start. A perfect
  conductor can hold a nonzero uniform field, by `exists_firstLondonEquation_not_secondLondonEquation`
  above.

**Decay below a flat surface.** `magneticField_eq_exp_neg_div_penetrationDepth_smul_of_bounded`: the sample fills the half-space
x₀ ≥ 0, with surface x₀ = 0, and the second London equation holds at every point with x₀ ≥ 0
(the London equation is not assumed for x₀ < 0). B(t, x) = b(x₀) is assumed to depend only on
x₀ at every point of space, including x₀ < 0, and V and J are smooth on all of space, as in the
results above. If, moreover, |B(t, x)| ≤ C for x₀ ≥ 0, then

  B(t, x) = e^{−x₀/λ_L} b(0)  for x₀ ≥ 0,

where b(0) is the field at the surface. This is the standard statement that a superconductor
screens an applied field within the penetration depth λ_L. The mathematical step is
`Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded`: a twice differentiable f with
f'' = k² f (k > 0) for x ≥ 0, bounded there, is f(x) = e^{−kx} f(0). The growing solution e^{kx}
is excluded by boundedness. It is applied to each component of b with k = 1/λ_L.

**Field direction and screening current below a flat surface.** Same setting (x₀ ≥ 0 the
sample, second London equation there, B(t, x) = b(x₀) everywhere, static E, Maxwell's equations,
V and J smooth). These results are in sections E and F of `MeissnerEffect.lean`.

- `magneticField_component_zero_eq_zero`: B₀(t, x) = 0 at every point x, inside the sample
  (x₀ ≥ 0) and outside it. The field is parallel to the surface. Boundedness is not needed. In
  the sample, ∇ × b(x₀) = (0, −b₂′(x₀), b₁′(x₀)) (`Space.curl_comp_eval_zero`), so the
  0-component of ∇ × (∇ × B) vanishes, and by `curl_curl_magneticField_apply_eq` it equals
  −(μ₀/Λ) B₀. Outside, Gauss's law ∇ · B = b₀′(x₀) = 0 (`Space.div_comp_eval`, with Physlib's
  `gaussLawMagnetic`) makes b₀ the same at every depth, so it is zero there too. B is smooth on
  all of space here, so there is no jump at the surface; in this smooth setting the result plays
  the role of the continuity of the normal component of B.
- `currentDensity_eq_exp_neg_div_penetrationDepth_smul_of_bounded`: if moreover |B| ≤ C for
  x₀ ≥ 0, then for x₀ ≥ 0

  J(t, x) = e^{−x₀/λ_L} / (μ₀ λ_L) · (0, b₂(0), −b₁(0)).

  This is the supercurrent that screens the field: it flows parallel to the surface (J₀ = 0), at
  right angles to the surface field b(0), and decays over λ_L like the field. It follows from
  static Ampère's law ∇ × B = μ₀ J (Physlib's `ThreeDimension.ampereLaw` with ∂E/∂t = 0) and the
  decay of B above. The screening of the field by supercurrents in a surface layer of
  thickness λ_L is in Tinkham, ch. 1, section 1.2 (see References); the explicit profile is the
  one-line consequence of Ampère's law used here.
- `norm_currentDensity_eq_exp_neg_div_penetrationDepth_mul_of_bounded`: with the same
  assumptions, |J(t, x)| = e^{−x₀/λ_L} / (μ₀ λ_L) · |b(0)| for x₀ ≥ 0. The size of the current is
  set by the full surface field |b(0)|, because b₀(0) = 0.
- `integral_currentDensity_Ioi_eq_of_bounded`: with the same assumptions, for every point y of
  the surface (y₀ = 0),

  ∫₀^∞ J(t, y + s ê₀) ds = (0, b₂(0), −b₁(0)) / μ₀ = (b(0) × ê₀) / μ₀,

  where ê₀ is the unit normal pointing into the sample. This is the total screening current per
  unit length of surface. It does not depend on λ_L. It matches the boundary condition
  ê₀ × (B_inside − B_outside) = μ₀ K for a current sheet K across which B falls from b(0) to 0,
  as the field does across the screening layer (a hand check, not a Lean statement). This
  boundary condition for B at a surface current is in Jackson, section 5.9 ("Boundary
  Conditions on B and H"), and the screening current flowing in a surface layer of thickness
  λ_L is in Tinkham, ch. 1, section 1.2 (see References). The proof integrates the current
  profile above with ∫₀^∞ e^{−s/λ_L} ds = λ_L (Mathlib's `integral_exp_mul_Ioi`).

The hypotheses can hold with a nonzero field. By a hand calculation, not checked in Lean, the
field B = B₀ e^{−x₀/λ_L} ê₂ (ê₂ the unit vector along x₂) with E = 0 and J = (∇ × B)/μ₀ obeys Maxwell's equations and the second
London equation everywhere, and is bounded for x₀ ≥ 0. No Lean declaration constructs this
example.

**Assumptions to be aware of.** Physlib's Maxwell equations hold on all of space for smooth
fields. So the uniform-field result describes a superconductor filling space. In the half-space
result the region x₀ < 0 must carry a smooth current; a sample in vacuum is not covered, because
there the supercurrent jumps to zero at the surface. J is the whole current, so normal
(non-superconducting) electrons are neglected. This is exact at zero temperature. It also holds
when the supercurrent is steady, because then E = 0 and no normal current flows. The density n is
an input of the London model; nothing here computes it, or its dependence on temperature.

## What is not shown

- A sample surrounded by vacuum, with the field outside it and the matching at the surface.
- Any microscopic theory of superconductivity (BCS, Eliashberg, or others), so nothing about the
  critical temperature T_c or how it depends on a material.
- Anything about real materials, pressure, or what can be made in a lab.

## References

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley (1999), section 12.9, pp. 603–604:
  the London equations, the screening equation, the penetration depth and the exponential decay
  of the field into a superconductor. Section 5.9: the boundary conditions on B and H at a
  surface, including n × (H₂ − H₁) = K for a surface current K. Section 5.15, pp. 208–212:
  Faraday's law, in differential form ∇ × E + ∂B/∂t = 0 as eq. (5.143) on p. 211. Page 603 also
  notes that a superconductor is perfectly diamagnetic, rather than only a perfect conductor.
  Jackson does not write out the curl step that gives ∂/∂t (Λ ∇ × J + B) = 0.
- F. London, H. London, *The electromagnetic equations of the supraconductor*,
  Proc. R. Soc. Lond. A 149, 71 (1935): the original London equations.
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed., Dover (2004), Chapter 1, section 1.2:
  the London equations with the parameter Λ = m/(n q²); the argument that the first equation and
  Faraday's law give ∂/∂t (∇ × ΛJ + B) = 0, as in a perfect conductor, and that the London
  brothers set this constant to zero; and the screening of an applied field by supercurrents
  flowing within the penetration depth of the surface.
