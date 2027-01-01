# Lamb shift: scratchpad

## Reading of the direction

The direction text says "lambda shifts"; with its title, this is read as the Lamb shift of
hydrogen: the splitting of levels with the same principal quantum number `n` and total angular
momentum `j` (first of all `2S_{1/2}` and `2P_{1/2}`), which are degenerate in Dirac's theory
and are split by QED radiative corrections. The "underlying theory" starts with the Dirac
(fine-structure) levels and their degeneracy, then the radiative shift itself.

## Done

All in `PhyslibFrontier/QuantumMechanics/Hydrogen/`, on Physlib's `HydrogenAtom` (mass `m`,
potential `-k / r`), with `c : SpeedOfLight` an explicit argument and Physlib's `Constants.ℏ`.

- `FineStructureConstant.lean`: `HydrogenAtom.fineStructureConstant c = k / (ℏ c)` (any
  dimension `d`), zero / nonzero / positive lemmas,
  `rydbergEnergy_eq_mul_fineStructureConstant_sq` (`Ry = m c² α² / 2`) and
  `energyLevel_eq_mul_fineStructureConstant_sq` (Bohr level
  `-(m c² α²) / (2 (levelIndex d n)²)`).
- `DiracEffectivePrincipalQuantumNumber.lean` (for `HydrogenAtom 3`):
  `diracEffectivePrincipalQuantumNumber c nᵣ κ = nᵣ + √(κ² - α²)`, written `N` below, for
  radial quantum number `nᵣ : ℕ` and Dirac quantum number `κ : ℤ`. Lemmas, all prefixed with
  the definition's name: `_neg` (independent of the sign of `κ`),
  `_eq_add_diracEffectivePrincipalQuantumNumber_zero` (`N(nᵣ, κ) = nᵣ + N(0, κ)`), `_nonneg`,
  `_pos`, `_zero_sq` (`N(0, κ)² = κ² - α²`), `_zero_lt_abs` (`N(0, κ) < |κ|`),
  `_zero_le_abs` (the same with `≤` and no hypothesis),
  `_sq_add_fineStructureConstant_sq_le_add_abs_sq` (`N² + α² ≤ (nᵣ + |κ|)²`) and
  `_lt_of_natAbs_lt` (at fixed `nᵣ + |κ|` it increases with `|κ|`).
- `DiracEnergyLevel.lean`: `diracEnergyLevel c nᵣ κ = m c² / √(1 + (α / N)²)` (rest energy
  included). Lemmas: `_eq_mul_sqrt` (`E = m c² √(N² / (N² + α²))`), `_zero`
  (`E = m c² √(1 - α² / κ²)`), `_pos`, `_lt_mul_sq` (below `m c²`),
  `_lt_of_diracEffectivePrincipalQuantumNumber_lt`, `_strictMono` (in `nᵣ`),
  `diracEnergyLevel_neg` (degeneracy of `κ` and `-κ`),
  `diracEnergyLevel_one_neg_one_eq_one_one` (`2S_{1/2}` = `2P_{1/2}`, the degeneracy the Lamb
  shift lifts) and `diracEnergyLevel_lt_of_natAbs_lt` (fine structure). Also
  `_eq_mul_sq_of_k_eq_zero` (`E = m c²` when `k = 0`) and `_le_mul_sq` (`E ≤ m c²` always).
- Comparison with the Bohr levels, section D of `DiracEnergyLevel.lean`. The energy measured
  from the rest energy satisfies `-Ry / N² ≤ E - m c² ≤ energyLevel n` when
  `nᵣ + κ.natAbs = n + 1`:
  `diracEnergyLevel_le_mul_sqrt` (`E ≤ m c² √(1 - α² / (nᵣ + |κ|)²)`, an equality for
  `nᵣ = 0`), `diracEnergyLevel_sub_mul_sq_lt_energyLevel` (strict, needs `k ≠ 0`),
  `diracEnergyLevel_sub_mul_sq_le_energyLevel` and
  `neg_rydbergEnergy_div_le_diracEnergyLevel_sub_mul_sq` (no hypothesis).
- The non-relativistic limit `c → ∞` at fixed `m`, `k`, `ℏ`: section C of
  `FineStructureConstant.lean`, section D of `DiracEffectivePrincipalQuantumNumber.lean` and
  section E of `DiracEnergyLevel.lean` (the fine-structure correction is in its section F).
  `SpeedOfLight` is a structure, so the limits are taken along the filter
  `comap SpeedOfLight.val atTop` (no new definition), with `c` bound in the function:
  `tendsto_fineStructureConstant_nhds_zero` (`α → 0`),
  `eventually_abs_fineStructureConstant_lt_one` (eventually `|α| < 1`, which discharges the
  `hα` hypothesis of the other lemmas inside a limit),
  `tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs` (`N → nᵣ + |κ|`, any `κ`),
  `tendsto_diracEnergyLevel_sub_mul_sq_nhds_energyLevel` (`E - m c² → energyLevel n` for
  `κ ≠ 0` and `nᵣ + κ.natAbs = n + 1`, squeezed between the two bounds of section D) and
  `tendsto_diracEnergyLevel_sub_diracEnergyLevel_nhds_zero` (the fine-structure splitting of
  two levels with the same `nᵣ + κ.natAbs` tends to `0`).
- The fine-structure correction of order `α⁴` (Eides–Grotch–Shelyuto, equation (5)), as a
  limit along the same filter, for `k ≠ 0` and `κ ≠ 0`. Write `p = nᵣ + |κ|`.
  - In `DiracEffectivePrincipalQuantumNumber.lean`:
    `add_abs_sub_diracEffectivePrincipalQuantumNumber` (`p - N = α² / (|κ| + N(0, κ))`, exact,
    for `|α| < 1`) and
    `tendsto_add_abs_sub_diracEffectivePrincipalQuantumNumber_div_fineStructureConstant_sq`
    (`(p - N) / α² → 1 / (2 |κ|)`).
  - In `DiracEnergyLevel.lean`, section F: the exact formula
    `diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div`
    (`E - m c² + Ry / N² = Ry α² (t + 2) / (t (t + 1)² N⁴)` with `t = √(1 + (α / N)²)`, no
    hypothesis: for `α = 0` or `N = 0` both sides vanish), then
    `tendsto_diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div_div_fineStructureConstant_sq`
    (`(E - m c² + Ry / N²) / α² → 3 Ry / (4 p⁴)`) and the result,
    `tendsto_diracEnergyLevel_sub_mul_sq_sub_energyLevel_div_fineStructureConstant_sq`
    (`(E - m c² - energyLevel n) / α² → -Ry (p / |κ| - 3 / 4) / p⁴` for
    `nᵣ + κ.natAbs = n + 1`, with `p` written `levelIndex 3 n`).
    The leading splitting of two levels with the same `nᵣ + κ.natAbs` follows by subtraction,
    `tendsto_diracEnergyLevel_sub_diracEnergyLevel_div_fineStructureConstant_sq`
    (`(E - E') / α² → Ry (1 / |κ'| - 1 / |κ|) / p³`).
  - Section D has the private helper `add_abs_eq_levelIndex_of_add_natAbs_eq`
    (`nᵣ + |κ| = levelIndex 3 n` when `nᵣ + κ.natAbs = n + 1`). It is private because its
    statement uses no definition of the file (from review); it can only be used inside
    `DiracEnergyLevel.lean`.
  - How the proofs go: the exact formula substitutes `m c² = 2 Ry / α²` and
    `α² = N² (t² - 1)`, then `field_simp; ring`. For the main limit,
    `(1 / N² - 1 / p²) / α² = ((p - N) / α²) (p + N) / (N² p²)`. The limits follow from
    `t → 1` and `N → p`. `Tendsto.div` gives a quotient of functions, so `rw [Pi.div_apply]`
    first in the pointwise identity.

Conventions: states are `(nᵣ, κ)`; principal quantum number `nᵣ + |κ|`, `j = |κ| - 1/2`,
`ℓ = κ` for `κ > 0` and `-κ - 1` for `κ < 0`. So `1S_{1/2} = (0, -1)`, `2S_{1/2} = (1, -1)`,
`2P_{1/2} = (1, 1)`, `2P_{3/2} = (0, -2)`. Physlib's Bohr level `energyLevel n` has `n`
starting at `0`, so it matches `nᵣ + κ.natAbs = n + 1` (`levelIndex 3 n = n + 1`).
Hypotheses used: `|H.fineStructureConstant c| < 1`, `κ ≠ 0`, and `H.k ≠ 0` for strict
inequalities.

Section G of `DiracEnergyLevel.lean` now gives closed forms for the ground state and all
three first excited levels, strict P ordering and the normalized P splitting limit. The exact
`diracEnergyLevel_zero_neg_two_sub_one_one_eq_rydbergEnergy_mul_sq_div`
rationalizes the splitting twice. For `|α| < 1`
the splitting lies between `Ry * α ^ 2 / 16` and `Ry * α ^ 2 / 16 + 2 * Ry * α ^ 4`.

The private denominator estimate uses `x = α²` and gives `1 ≤ D ≤ 16` and `16 - D ≤ 32 x`.

The exact gap and denominator bounds share the three square identities in the private
`diracEnergyLevel_zero_neg_two_and_one_one_eq_mul_sqrt_and_radical_sq_eq` lemma.

`LeadingLogarithmicCorrection`, `LeadingLogarithmicEnergyLevel` and `LeadingLogarithmicLambShift` implement
Eides et al. section V eq. (30) for hydrogen (fixed point nucleus, Z = 1), as input.
The S correction scales as the inverse cube of principal quantum number. The 2S–2P
shift is positive for weak attraction and is negligible compared with the P gap as
c tends to infinity. The corrected 2S level eventually lies below the upper P level.

`LeadingLogarithmicLambShiftRatio.lean` bounds the leading log shift relative to the
Dirac P splitting and gives its coefficient 32/(3π) after division by α log(1/α)
as c tends to infinity. For 137 ≤ 1/α ≤ 138 the ratio is between 0.118 and 0.123,
so `LeadingLogarithmicEnergyLevelOrdering.lean` places 2S between the P levels via its
ordering criterion. The error bounds cover the approximation
of the Dirac denominator only, not missing radiative corrections.

`BohrRadius`, `ContactDensity`, `LeadingLogarithmicElectronMeanSquareRadius` and
`CoulombContactShift` now recover the correction and splitting from the contact formula,
taking the density and radiative radius as inputs.

`leadingLogarithmicElectronMeanSquareRadius_eq` gives the reduced Compton wavelength
formula used in the positivity proof and the conversion to Bohr units.

`coulombContactShift_one_neg_one_sub_one_one_eq_leadingLogarithmicLambShift` identifies
 the 2S–2P contact shift difference with the leading logarithmic Lamb shift.

Section C of both Dirac files now bounds within-shell separations below by their
leading terms via the effective number separation and energy derivative. The P gap
is at least Ry α²/(2 p³) for principal quantum number p ≥ 2. Section C of
`LeadingLogarithmicEnergyLevel` proves uniform smallness relative to this gap as c grows.
`LeadingLogarithmicLambShift` bounds the shift relative to the leading P gap term;
`LeadingLogarithmicEnergyLevelOrdering` puts every excited S level between its P partners
with the shift below 12.3 percent of the gap for 137 ≤ 1/α ≤ 138 (leading log only).

`LeadingVacuumPolarizationCorrection` takes the contact potential of Eides et al.
eq. (31) as input and derives eq. (32). The S shift cancels in the specific difference.
It cancels 2–2.1 percent of leading log for inverse coupling between 137 and 138,
preserving excited S/P ordering, and is relatively negligible as c grows.
`FineStructureConstant` now provides the shared logarithm bounds.

`OneLoopVacuumPolarization` derives the contact coefficient and recovers the leading
polarization shift from the renormalized electron loop (de Rafael eq. 4.3, opposite sign).
It bounds the momentum kernel, not the error in the energy shift.
The bounds use momentum units of `2 m c` and wave number units of `2 m c / ℏ`.
Both the ratio and the contact shift use the limit as wave number tends to zero.

Section D bounds the deficit from the quadratic loop approximation with leading term
`4 α t⁴ / (35 π)`. The potential minus its contact coefficient has leading term
`k α (ℏ / (m c))⁴ q² / 35`, strictly positive at nonzero wave number for attraction.

Bethe's 1947 nonrelativistic calculation is in `QuantumMechanics/DipoleSpectrum/`. `Basic.lean`
has the structure `DipoleSpectrum` (the distribution of `|<m|p|n>|^2` over `omega = E_m - E_n`, a
measure bounded below), `EnergyWeightedStrength.lean`, `LogarithmicStrength.lean` and
`BetheLogarithm.lean` the energy weighted strength, logarithmic strength and Bethe logarithm, and `BetheSelfEnergy.lean` the renormalized self-energy, mass
renormalization (no downward transitions) and its large cutoff limit. The limit of the photon
integral, `tendsto_integral_mul_log_sub`, is in `LogarithmicStrength.lean`. Hydrogen does not use
`DipoleSpectrum` yet. Bethe's paper is closed access, so cite it only as a whole and cite
specific content to open sources.

## Next steps

0. Apply `DipoleSpectrum` to hydrogen in `Hydrogen/BetheLambShift.lean` (this built before being
   left out for size). Define `betheLambShift S P` as the `betheSelfEnergy` of `2S` minus `2P`
   with `alpha`, `m`, `c` of the atom and cutoff `m c^2`; put it first in the file. Take the sum
   rule as hypothesis: `S.energyWeightedStrength = 2 pi hbar^2 k contactDensity nr kappa`. Then
   `2 alpha / (3 pi (m c)^2) * strength * log (1 / alpha^2) = leadingLogarithmicCorrection`
   (`field_simp; ring`), and for `E0 = Ry`, `log (m c^2 / Ry) = log 2 + log (1 / alpha^2)`, so by
   `tendsto_integral_mul_log_sub` composed with `m c^2 -> atTop`, as `c` tends to infinity,
   `(betheLambShift - leadingLogarithmicLambShift) / alpha^3` tends to
   `Ry / (3 pi) * (log 2 - S.betheLogarithm Ry + P.logarithmicStrength Ry / S strength)`,
   with `P` strength zero. Cite Eides et al. eq. (40),
   <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S8.E40> (it adds relativistic constants).

Bound-state averaging of the full kernel remains separate from the low momentum expansion.

1. Optional strengthening of the fine-structure correction, which is so far only a limit: a
   bound on `E - m c² - energyLevel n` with an explicit error term of order `α⁶`, and possibly
   a definition of the correction itself (for example a `fineStructureEnergy` in its own
   file) so that later results on the Lamb shift can compare with it. The exact formula
   `diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div` and
   `add_abs_sub_diracEffectivePrincipalQuantumNumber` are the starting points: bound `t` and
   `N` instead of taking their limits.
2. Prove the energy weighted sum rule and build the dipole spectrum of hydrogen states from the spectral
   theorem (needs the Hamiltonian's spectrum); numerical bounds on the Bethe logarithms.
   Add the relativistic part of one-loop self-energy and the anomalous moment as further terms.
   Derive the radiative radius, the contact interaction and the electron loop integral from QED.
   For ions keep the radiative coupling separate from the Coulomb coupling.
3. Derive the contact density from the wavefunction at the origin `|ψ_{n00}(0)|² = 1 / (π n³ a³)` with Bohr radius
   `a = ℏ / (m c α)`; Physlib has the hydrogen Hamiltonian but no eigenfunctions yet.
4. Long term: derive the Dirac levels from the Dirac Hamiltonian with a Coulomb potential
   (radial equation), and the shift from first-order perturbation theory. Neither exists yet;
   the levels are currently definitions, as Physlib's Bohr levels in `Rydberg.lean` are.

## Notes

- References: Eides, Grotch, Shelyuto, "Theory of light hydrogenlike atoms"
  (`eides_grotch_shelyuto_2001`, readable at ar5iv, section II for the Dirac levels and section
  V for the physical origin of the Lamb shift), and Wikipedia "Hydrogen-like atom".
- One definition per file (Organization handbook): the fine-structure constant, the effective
  principal quantum number and the energy level each have their own file.
- Naming (from review): use the standard name of a quantity for its definition (the first
  version called the effective principal quantum number `diracLevelIndex`, and was sent back),
  and let the name of an inequality lemma say its right-hand side (`_zero_lt_abs`,
  `_le_mul_sq`), not stop at `_lt` or `_le`.
- In `DiracEnergyLevel.lean` docstrings, `n` is the index of Physlib's Bohr level (principal
  quantum number `n + 1`), so write the principal quantum number as `nᵣ + |κ|` there.
- Docstrings (from review): say what `nᵣ`, `κ` and `E` are in every docstring that uses them.
  Don't call `E - m c²` the binding energy (that is the positive `m c² - E`); call it the energy
  measured from the rest energy. Call Physlib's `levelIndex` the principal quantum number of the
  level `n` (`n + 1` in three dimensions), not "the level index". Write it as `levelIndex d n`
  in formulas, and the Bohr level as `energyLevel n`: a made-up symbol for a Lean definition
  (the second version wrote `L n` and `E_n`) was sent back. Say there that `d` is the number
  of spatial dimensions.
- Docstrings of limits (from review): state the result once, as the limit. A docstring that
  gave the formula "to leading order" and then again "precisely" as a limit was sent back.
  Explain the symbols in one sentence and give the hypothesis in a separate one ("This holds
  when ...").
- Proofs (from review): an exact formula proved inside a limit proof is physics of its own, so
  give it its own lemma for a single `c`, and let the limit lemma only rewrite with it.
