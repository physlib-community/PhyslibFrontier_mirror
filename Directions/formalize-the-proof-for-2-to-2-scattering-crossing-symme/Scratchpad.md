# Crossing symmetry for 2-to-2 scattering: scratchpad

Goal: the Bros–Epstein–Glaser (BEG) theorem. The amplitudes of `A + B → C + D`,
`A + C̄ → B̄ + D` and `A + D̄ → C + B̄` are boundary values of one analytic function of the
Mandelstam variables on the complex mass shell. Nothing of the proof itself is formalized yet;
only the kinematics below.

Conventions: all four four-momenta are counted as incoming (outgoing `p` is recorded as `-p`),
particles are labelled `0, 1, 2, 3 : Fin 4`, Physlib's metric is mostly minus, and the time
component of a four-momentum is `E / c`. No factor of `c` is put into the Mandelstam invariants:
they are Minkowski squares of four-momenta.

## Done

- `PhyslibFrontier/QFT/TwoToTwoKinematics/Basic.lean`: the structure `TwoToTwoKinematics d`
  (`momentum : Fin 4 → Lorentz.Vector d`, `sum_momentum : ∑ i, momentum i = 0`), the three
  pairings of conservation (`momentum_zero_add_momentum_one` etc.), the constructor
  `ofIncomingOutgoing p₁ p₂ p₃ p₄ h` from the textbook convention `p₁ + p₂ = p₃ + p₄`, the
  relabelling action of `Equiv.Perm (Fin 4)` (`(σ • K).momentum (σ i) = K.momentum i`) and the
  action of `LorentzGroup d`.
- `PhyslibFrontier/QFT/TwoToTwoKinematics/Mandelstam.lean`: `K.mandelstam i j`, the Minkowski
  square of `K.momentum i + K.momentum j`. `s`, `t`, `u` are `K.mandelstam 0 1`, `0 2`, `0 3`.
  Proved: symmetry, the second form of each from conservation, `s + t + u = ∑ i ⟪kᵢ, kᵢ⟫ₘ`
  (`mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three`), equivariance under
  relabelling (`perm_smul_mandelstam`, `swap_smul_mandelstam`: exchanging `1` and `2` exchanges
  `s` and `t`), Lorentz invariance, and the textbook forms `t = (p₁ - p₃)²`, `u = (p₁ - p₄)²`.

## Next steps

1. Mass shell and physical regions (new files in `QFT/TwoToTwoKinematics/`, one definition
   each). An on-shell condition for masses `m : Fin 4 → ℝ`, with
   `s + t + u = ∑ i, (m i * c)²`. The physical region of a channel: two particles on
   `Lorentz.Vector.massShell c (m i)`, the other two on `-(massShell c (m i))` (both in
   `Relativity/Tensors/RealTensor/MassShell/Basic.lean`). Show that relabelling maps the
   `s`-channel region onto the `t`- and `u`-channel regions, that the three regions are disjoint
   (the reason crossing needs analytic continuation), and the threshold `s ≥ ((m₀ + m₁) c)²`
   (needs the reversed Cauchy–Schwarz inequality; see
   `sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows` in `Relativity/Causality/`).
2. Complex kinematics: complex four-momenta summing to zero, the complex mass shell
   `kᵢ² = (mᵢ c)²`, complex Mandelstam invariants, and the real kinematics as its real points.
   Check Physlib's complex Lorentz vectors (`Relativity/Tensors/ComplexTensor/`) first.
3. The amplitude as a Lorentz-invariant function on the mass shell, hence a function of `s` and
   `t`, and the precise statement of the crossing property as a `Prop`.
4. The analyticity input of BEG (LSZ reduction, retarded functions, the primitive domain) and the
   analytic completion argument. This is the bulk of the work and will need many changes; read
   the BEG paper section by section before planning it.

## Notes

- The Project Euclid PDF of BEG could not be read by the web fetch tool (empty page), so the
  files cite only its abstract. Mizera, arXiv:2104.12776 (`mizera2021_crossing`), is an open
  source with the same conventions (all incoming, mostly minus), but it names `t` and `u` the
  other way round.
- `open Lorentz Vector` also opens the root `Vector` namespace, which makes `add_comm` and
  `sub_eq_add_neg` ambiguous. Use `open Lorentz Lorentz.Vector` and `_root_.add_comm`.
- The structure is for four particles only. A general `n`-particle version was not attempted,
  since the direction is about the 2-to-2 case.
