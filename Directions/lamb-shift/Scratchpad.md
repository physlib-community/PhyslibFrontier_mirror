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

Conventions: states are `(nᵣ, κ)`; principal quantum number `nᵣ + |κ|`, `j = |κ| - 1/2`,
`ℓ = κ` for `κ > 0` and `-κ - 1` for `κ < 0`. So `1S_{1/2} = (0, -1)`, `2S_{1/2} = (1, -1)`,
`2P_{1/2} = (1, 1)`, `2P_{3/2} = (0, -2)`. Physlib's Bohr level `energyLevel n` has `n`
starting at `0`, so it matches `nᵣ + κ.natAbs = n + 1` (`levelIndex 3 n = n + 1`).
Hypotheses used: `|H.fineStructureConstant c| < 1`, `κ ≠ 0`, and `H.k ≠ 0` for strict
inequalities.

## Next steps

1. Non-relativistic limit: `diracEnergyLevel c nᵣ κ - m c²` tends to the Bohr level as
   `c → ∞` (`SpeedOfLight` is a structure, so take the limit over its value). The two bounds
   of section D squeeze it: `-Ry / N²` tends to `-Ry / (nᵣ + |κ|)²`, since `N → nᵣ + |κ|` as
   `α → 0`. Then the fine-structure expansion to order `α⁴`,
   `E ≈ m c² (1 - α² / (2 n²) - α⁴ / (2 n⁴) (n / |κ| - 3 / 4))` with `n = nᵣ + |κ|`
   (Eides–Grotch–Shelyuto, equation (5)), as a bound or a limit.
2. The named low-lying states (the last two were checked to compile and left out only for
   size):
   - closed forms of the `n = 2` levels, `E(2S_{1/2}) = m c² √((1 + √(1 - α²)) / 2)` and
     `E(2P_{3/2}) = m c² √(1 - α² / 4)` (the second is `diracEnergyLevel_zero`);
   - the ground state `diracEnergyLevel c 0 (-1) = m c² √(1 - α²)` for `|α| < 1` (rewrite
     with `diracEnergyLevel_zero`, then `simp`);
   - `2P_{1/2}` below `2P_{3/2}`, `diracEnergyLevel c 1 1 < diracEnergyLevel c 0 (-2)`
     (`diracEnergyLevel_lt_of_natAbs_lt` with `one_ne_zero` and two `by decide`).
3. The Lamb shift itself. Define the shifted levels as Dirac level plus a radiative correction,
   and the Lamb shift as the `2S_{1/2}`–`2P_{1/2}` difference. Leading order for S states:
   Bethe's formula `ΔE = (4 α (Zα)⁴ m c² / (3 π n³)) (ln(1 / (Zα)²) - ln k₀ + 19/30)`, or
   the estimate `ΔE = (2 π Zα / 3) ⟨r²⟩ |ψ(0)|²` (Eides–Grotch–Shelyuto, section V,
   eqs. (29) and (30)); P states have `ψ(0) = 0`. In that estimate `⟨r²⟩` is the mean-square
   radius of the electron's charge, smeared by the emission and absorption of virtual photons
   (in Welton's picture the mean-square displacement `⟨(δr)²⟩` of the electron by the vacuum
   field). It is not the expectation of `r²` in the bound state `ψ`. The formula is in natural
   units `ℏ = c = 1`, so with `Constants.ℏ` and `c : SpeedOfLight` it needs factors of `ℏ`
   and `c`. Bethe's formula is written here from memory. Check the constants of both formulas
   against a reference before formalizing them. Note: `HydrogenAtom` only has `k`, so
   `fineStructureConstant` is `Zα`; the radiative `α` (coupling of the electron to the
   radiation field) is the same number only for `Z = 1`. A hydrogen-like ion needs `Z` or the
   radiative `α` as a separate input.
4. The wavefunction at the origin `|ψ_{n00}(0)|² = 1 / (π n³ a³)` with Bohr radius
   `a = ℏ / (m c α)`; Physlib has the hydrogen Hamiltonian but no eigenfunctions yet.
5. Long term: derive the Dirac levels from the Dirac Hamiltonian with a Coulomb potential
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
