# Crossing symmetry for 2-to-2 scattering: scratchpad

Goal: the Bros–Epstein–Glaser (BEG) theorem. The amplitudes of `A + B → C + D`,
`A + C̄ → B̄ + D` and `A + D̄ → C + B̄` are boundary values of one analytic function of the
Mandelstam variables on the complex mass shell. The general proof remains open;
the results below cover kinematics and conditional scalar amplitude descent.

Conventions: all four four-momenta are counted as incoming (outgoing `p` is recorded as `-p`),
particles are labelled `0, 1, 2, 3 : Fin 4`, Physlib's metric is mostly minus, and the time
component of a four-momentum is `E / c`. No factor of `c` is put into the Mandelstam invariants:
they are Minkowski squares of four-momenta.

## Done

- `PhyslibFrontier/QFT/TwoToTwoKinematics/Basic.lean`: the structure `TwoToTwoKinematics V`
  (`momentum : Fin 4 → V`, `sum_momentum : ∑ i, momentum i = 0`), the three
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
- `PhyslibFrontier/QFT/TwoToTwoKinematics/IsOnShell.lean`: `K.IsOnShell c m` for masses
  `m : Fin 4 → ℝ`, `⟪kᵢ, kᵢ⟫ₘ = (m i * c)²` with either sign of the energy. Proved: behaviour under
  relabelling (`σ • K` for `m` is `K` for `m ∘ σ`), Lorentz invariance,
  `s + t + u = ∑ i, (m i * c)²` (`IsOnShell.sum_mandelstam`), and the products `⟪kᵢ, kⱼ⟫ₘ` in terms
  of the Mandelstam invariants (`IsOnShell.two_mul_minkowskiProduct_momentum`).
- `PhyslibFrontier/QFT/TwoToTwoKinematics/PhysicalRegion.lean`: `physicalRegion c m i j`, the
  kinematics with `i`, `j` on `massShell` and the other two on `-massShell`. The `s`-, `t`- and
  `u`-channels are the pairs `0 1`, `0 2`, `0 3`. Proved: relabelling maps the regions onto each
  other (`perm_smul_mem_physicalRegion_iff`, `swap_smul_mem_physicalRegion_iff`), orthochronous
  Lorentz invariance, the thresholds for the incoming and outgoing pairs, the bound
  `((m i - m k) c)²` on a momentum transfer, and that the regions are disjoint, for positive masses
  even in the values of the Mandelstam variables.
- `PhyslibFrontier/Relativity/Tensors/RealTensor/MassShell/Basic.lean`, section I: the bounds on
  `⟪p + q, p + q⟫ₘ` and `⟪p - q, p - q⟫ₘ` for two particles on their mass shells.
- `PhyslibFrontier/Relativity/Tensors/ComplexTensor/Vector/Basic.lean`: `ComplexVector.ofReal`, a
  real `Lorentz.Vector 3` as a complex Lorentz vector. It is injective and agrees with Physlib's
  `inclCongrRealLorentz`, which starts from `ContrMod 3` instead.
- `PhyslibFrontier/Relativity/Tensors/ComplexTensor/Vector/MinkowskiProduct.lean`:
  `ComplexVector.minkowskiProduct`, bilinear over `ℂ` with no conjugation. Proved: the form in
  components, symmetry, invariance under `ComplexVector.lorentzGroupRep`, and agreement with the
  real product.
- Use `TwoToTwoKinematics ComplexVector` in the same QFT folder. `map ComplexVector.ofReal`
  embeds real kinematics (`map_injective`, `mem_range_map_iff`, `mandelstam_map_ofReal`).
  `HasMinkowskiProduct` supplies the shared bilinear form for Mandelstam invariants.
- `IsOnShell.lean` shares the checked `FourMomentumSpace` assumptions between the definition
  and lemmas. `algebraMap ℝ R` maps the real mass-shell value into the scalar ring.
  `isOnShell_iff_complexVector_minkowskiProduct` states the complex condition in both directions.
  Relabelling, the Mandelstam sum and pair products hold also for complex momenta.
  `isOnShell_map_ofReal_iff` recovers the real shell. The documentation explains how the
  scalar map lets the same real masses enter both equations.

- `RealPart.lean` and `ImaginaryPart.lean` define the complex vector projections. The latter
  proves reconstruction. `MinkowskiProduct.lean` splits the product into real equations.
  `TwoToTwoKinematics.ofRealImaginary` in `OfRealImaginary.lean` recombines conserved parts. `mandelstam_re`,
  `mandelstam_im`, `isOnShell_iff_realPart_imaginaryPart` and `IsOnShell.mandelstam_im` give real equations.

- `ComplexLorentzGroup.lean` defines the full complex group and `ToComplexLorentzGroup.lean`
  defines `LorentzGroup.toComplexLorentzGroup`. The vector projections commute with real transformations.
  `ComplexLorentzGroupAction.lean` proves shell and Mandelstam invariance.
  `RealLorentzGroupAction.lean` gives covariance of embedding, projection and reconstruction.
  `PhysicalRegion.lean` uses `disjoint_complexLorentzGroup_orbit_map_ofReal_of_mem_physicalRegion`
  to separate complex Lorentz orbits using the crossed pair’s transfer bound and production threshold.

- `MassShell/CenterOfMassMomentum.lean` constructs a back-to-back pair.
  `CenterOfMassScattering.lean` supplies the witness for `PhysicalRegionMandelstamRange.lean` and `image_mandelstam_physicalRegion_perm`:
  for positive masses in at least one spatial dimension each channel invariant ranges from
  the larger threshold to infinity, including the endpoint.

- `BoostRotation.lean` in the complex vector and scattering folders constructs an entire
  curve from any configuration to total reversal on its Lorentz orbit, preserving the shell
  and invariants. Real rapidity invariance extends on a connected analytic domain at fixed
  angle. This does not connect distinct channels.

- `RapidityMomentum.lean` and `ForwardScattering.lean` give an entire on-shell family at
  zero transfer with masses `(m,n,m,n)`. For positive masses the strip edges are physical
  s and u configurations. Inside, for positive real rapidity part, Im s > 0 and Im u < 0.
  This is not amplitude analyticity.

- `TransverseMass.lean`, `TransverseRapidityMomentum.lean` and `FixedTransferScattering.lean` extend the elastic
  strip to fixed transfer `t = -(2 q c)²`. The s invariant reduces to forward scattering
  at transverse masses. Both physical edges and interior signs hold for positive masses.

- `ComplexTensor/Vector/Topology.lean` and `TwoToTwoKinematics/Topology.lean` give component
  topologies, continuous invariants and closed complex shell. `FixedTransferStrip.lean` proves
  connectedness of the right half-strip image, exclusion of real points for positive masses,
  and membership of both physical edges in its frontier. This does not establish analyticity.
  The strip lemmas document the rapidity bounds and identify the s and u edges at imaginary
  rapidities zero and π, respectively.

- `TransverseMass.lean` supplies coefficient positivity. `FixedTransferScattering.lean`
  proves the s derivative is nonzero for positive masses and positive real part of rapidity.
  It uses `Complex.bijOn_cosh` to prove the s bijection from the open rapidity half-strip
  to the upper half-plane for positive masses.
- `FixedTransferStrip.lean` section D uses the rapidity bijection to prove the s bijection
  on the momentum image. The u coordinate maps that image bijectively to the lower half-plane.
  Their sum is constant even on the closure. Uniqueness is only within this family.
- `FixedTransferRapidity.lean` in `QFT/TwoToTwoKinematics` inverts s for positive masses.
  The branch is holomorphic on the upper half-plane and transfers limits in both directions
  on the two physical edges at positive real rapidity. Momentum components are holomorphic
  in s there (in the open half-plane). No amplitude analyticity is assumed for these results.
  The limit lemmas specify the target range and compare approaches within the open rapidity
  half-strip and the upper s half-plane. The limit docstrings identify the fixed-transfer s map.

- `FixedTransferRapidityExtension.lean` extends the branch continuously using distances to
  the two endpoints. Limit transfer holds on the whole closed right half-strip, even at
  zero and iπ. `FixedTransferStrip.lean` proves the s invariant is bijective from the closure of the momentum strip onto
  the closed upper half-plane. This still concerns only the elastic family.
  The distance lemma names identify both invariants and the limit docs specify both approaches.
  The inverse limit docstring distinguishes the target rapidity from its s value.

- `ComplexLorentzGroupTopology.lean` proves continuity of the group operations and action,
  and places the boost-rotation family (including total reversal) in the identity component.
  `ConnectedLorentzSaturation.lean` shows that saturation preserves connectedness. For the
  massive elastic strip each s value labels one orbit and both edge orbits lie in the frontier.

- `FixedTransferAmplitude.lean` descends invariant scalar amplitudes on the saturated
  elastic strip to s, with uniqueness on the upper half-plane. Analyticity and limits
  on both edges transfer from rapidity if assumed. Limits also hold on edge orbits.

  The docstrings specify the transverse scale and the two limit domains.
  The two-channel lemma states both analyticity domains in its docstring.

  The orbit limit docstring distinguishes closed half-strip targets from interior approaches.

- `ComplexLorentzGroupAlignment.lean` uses `LorentzReflection.lean` to align equal non-null complex vectors while fixing their common
  orthogonal complement. `IsOnShell.lean` proves that at fixed masses s and t
  determine all Gram entries. `HasNonNullResiduals.lean` uses them to classify full complex Lorentz orbits when the first
  three successive orthogonal residuals are non-null.

- `HasCompatibleResiduals.lean` generalizes the full group alignment argument to matching
  dependencies. `ForwardScatteringOrbit.lean` classifies massive forward configurations
  at nonzero sinh of rapidity by zero transferred four-vector and the s invariant.

- `MandelstamPair.lean` and `MandelstamAmplitude.lean` descend scalar amplitudes invariant
  under the full complex Lorentz group to (s,t) on common shells with non-null residuals.
  Local representatives give conditional analyticity, uniqueness and boundary limit transfer.

- `IsScalarCrossingOn.lean` formulates pointwise scalar crossing on three nonempty physical
  sets, proves uniqueness from an interior germ and Lorentz invariance, and treats entire
  amplitudes at positive masses. The momentum-space criterion assumes local analytic
  representatives and boundary lifts; no field-theoretic analyticity or prescription follows.

- `CausallyFollows.lean` section F: the causal future of the origin is closed under addition, and a
  nonzero causal vector has positive Minkowski product with every vector of the open forward cone. `InteriorFutureLightCone.lean` section E: the open cone at the
  origin is open and closed under positive scaling.
- `ComplexVector/ForwardTube.lean` defines `forwardTube` and `backwardTube` (imaginary part in the
  open cone, or its negative), proves openness, and gives the sign of `Im ⟪p, p⟫` from a nonzero
  causal real part. Continuity of `imaginaryPart` is in `ComplexVector/Topology.lean`.
- `TwoToTwoKinematics/PairForwardTube.lean` defines `pairForwardTube i j` and `pairBackwardTube i j`
  (open), and proves that at real parts in `physicalRegion c m i j` the Mandelstam variable of the
  incoming pair has positive (forward) or negative (backward) imaginary part. `CrossingTube.lean`
  has `crossingTube` (forward for `0 1`, backward for `0 3`, open): `Im s > 0` at `s`-channel real
  parts and `Im u < 0` at `u`-channel real parts. `PhysicalRegion.lean` has the causal character of
  the incoming pair and `Mandelstam.lean` the complex Minkowski form of `mandelstam`. The tubes are
  not intersected with the shell, and no connectedness or analyticity is proved.
- `CenterOfMassEnergyFraction.lean` and `RelativeMomentum.lean`: with `P = k₀ + k₁`
  (`totalMomentum`, in `Basic.lean`; `momentumSquare` is in `Mandelstam.lean`), each momentum
  splits into an energy fraction of `P` (`centerOfMassEnergyFraction`, with
  `relativeMomentumSquare`, in `CenterOfMassEnergyFraction.lean`) and a relative momentum
  orthogonal to it,
  `r` (incoming) and `q` (outgoing, from `-k₂`). Proved: orthogonality, `r²` and `q²` from `s`
  and the masses, `t` from `r · q`, and covariance under the complex Lorentz group.
- `TransverseMomentum.lean`: `e` (`transverseMomentum`), the part of `q` orthogonal to `r`, its
  orthogonality to `P`, `r`, `k₀` and `k₁`, its expression in the momenta, and covariance. The part
  of `k₂` orthogonal to `k₀`, `k₁` has square `e²`
  (`minkowskiProduct_self_momentum_two_sub_eq_minkowskiProduct_self_transverseMomentum`).
- `HasNondegenerateScatteringPlane.lean`: `s ≠ 0`, `r² ≠ 0`, `e² ≠ 0`. Lorentz invariant and
  open in momentum space. For `k₀² ≠ 0` and `s ≠ 0` it is equivalent to `HasNonNullResiduals`.
  On a mass shell it depends only on `(s, t)` (`transverseMomentumSquare` in
  `TransverseMomentum.lean`), and for `m 0 ≠ 0` those identify one complex Lorentz orbit.

## Next steps

1. `OfRelativeMomenta.lean`: kinematics `(αP+r, (1-α)P-r, -(γP+q), -((1-γ)P-q))` via
   `ofIncomingOutgoing`, with mass squares and `s`, `t` for `P·r = P·q = 0`. Put
   `(a • P + v)² = a² P² + v²` with the `ComplexVector` Minkowski product lemmas.
   `MandelstamSection.lean`: local momenta `mandelstamSection Z (w, v)`. With `z = (w/s)^½`,
   `β = (ρ₀₁(w)/r²)^½`, `x = ((α(w)-γ(w))² w + ρ₀₁(w) + ρ₂₃(w) - v)/(2 β r²)` and
   `y = ((ρ₂₃(w) - x² r²)/e²)^½`, take `P' = z P`, `r' = β r`, `q' = x r + y e`. Then it is `Z`
   at `Z.mandelstamPair`, keeps the masses (`w ≠ 0`), has pair `(w, v)` (`β ≠ 0`) and is analytic
   there (`AnalyticAt.cpow`, all bases equal `1`; `Complex.cpow_ofNat_inv_pow` for squares).
   About 450 lines with `OfRelativeMomenta`. State analyticity of the energy fraction and of
   `ρ` as separate lemmas, and in docstrings say "the momenta of `mandelstamSection`".
2. Analytic amplitudes, in a separate file: on `{on shell} ∩ U` (`U` open and nondegenerate,
   `m 0 ≠ 0`) the `(s, t)` image is open and `mandelstamAmplitude` is analytic there for
   invariant amplitudes analytic in the sixteen momentum components (define these in their own
   file or in `Basic.lean`). This discharges `hi` of `isScalarCrossingOn_mandelstamAmplitude`.
3. Discharge `hl`: at a real physical `K` with a nondegenerate plane, `mandelstamSection` tends
   to `K.map ofReal`; show it lands in the momentum domain (step 4).
4. Tubes: for real `K` in `physicalRegion c m 0 1`, the incoming total momentum of the section is
   `z • (k₀ + k₁)` with `k₀ + k₁` future timelike, and `Im z` has the sign of `Im s` nearby. So it
   lies in `pairForwardTube 0 1` or `pairBackwardTube 0 1`, and physical points are limits of
   on-shell tube points. Relabel with `Equiv.swap 1 j` for other channels.
5. Prove the tube domains and the on-shell domains connected (the `hc` hypothesis of
   `isScalarCrossingOn_mandelstamAmplitude`) and add the `t`-channel tube.
6. Handle remaining exceptional spans (including nonzero null residuals, forward scattering and
   `s = 0`) and classification for the identity component.
7. Extend descent beyond full-group invariance and develop distributional boundary values.
8. The analyticity input of BEG (LSZ reduction, retarded functions, the primitive domain) and the
   analytic completion argument. This is the bulk of the work and will need many changes; read
   the BEG paper section by section before planning it.

## Notes

- The Project Euclid PDF of BEG could not be read by the web fetch tool (empty page), so the
  files cite only its abstract. Mizera, arXiv:2104.12776 (`mizera2021_crossing`), is an open
  source with the same conventions (all incoming, mostly minus), but it names `t` and `u` the
  other way round.
- `open Lorentz Vector` also opens the root `Vector` namespace, which makes `add_comm` and
  `sub_eq_add_neg` ambiguous. Use `open Lorentz Lorentz.Vector` and `_root_.add_comm`.
- Physlib's `ComplexVector` is for three dimensions of space only, so the complex kinematics are
  too, while the real ones are for any `d`.
- Name a lemma about `s + t + u` after the three invariants (`mandelstam_zero_one_add_...`), not
  `sum_mandelstam`, which reads as a `Finset.sum`. The real `IsOnShell.sum_mandelstam` still has
  the short name.
- The structure is for four particles only. A general `n`-particle version was not attempted,
  since the direction is about the 2-to-2 case.
