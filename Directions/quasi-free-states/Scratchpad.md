# Quasi-free states: scratchpad

Reference: Dereziński, math-ph/0511030, Section 9.1 (bosonic quasi-free vectors, (9.70),
Theorems 9.2–9.4). Convention there and here: `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` and
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`, so `Var Φ(y) = η(y, y)/2`. With this normalisation Dereziński's
Thm 9.3(1) is off by a factor 2: the two-point function is `(η(x, y) + η(y, x))/4 + iω(x, y)/2`,
and the sharp bound is `|ω(x, y)| ≤ √η(x, x) √η(y, y)` (his 9.3(2) has an extra factor 2).

## Done

- `QuantumMechanics/WeylSystem/IsQuasiFree.lean`: `WeylSystem.IsQuasiFree W η Ψ` (vector states of
  a Weyl system on a Hilbert space with Gaussian Weyl expectation values). Normalisation,
  `η(y, y) ≥ 0`, uniqueness of `η(y, y)`, overlaps `⟨W(x) Ψ, W(y) Ψ⟩` from `η`, coordinate change
  (`comp`), Bogoliubov transformations (`of_comp`), existence of a quasi-free vacuum (from
  `VacuumProjection.lean`) and of squeezed vacua for every symplectic `S`
  (`exists_isQuasiFree_vacuumCovariance_compl₁₂`).
- Same file, section C: two-point function as a difference-quotient limit
  (`tendsto_inner_apply_smul_sub_apply_smul_sub`: `t⁻² ⟨W(tx)Ψ - Ψ, W(ty)Ψ - Ψ⟩ →
  (η(x,y)+η(y,x))/4 + iω(x,y)/2`), Robertson–Schrödinger relation
  `robertson_schrodinger_uncertainty`, and Heisenberg `heisenberg_uncertainty`.
- Same file, section D: field operators `Φ(x) = WeylSystem.generator x`, no regularity needed.
  `tendsto_inv_smul_inner_apply_smul_sub_one` (`⟨Ψ, W(tx)Ψ⟩` flat at `t = 0`),
  `inner_smul_apply_smul_sub_smul_apply_smul_sub` (closed form of the overlap of difference
  quotients at two times), `mem_domain_generator` (Ψ is in every field's domain), `tendsto_smul_apply_smul_sub`,
  `inner_generator_eq_zero` (mean zero), `inner_generator_generator` (two-point function
  `⟨Φ(x)Ψ, Φ(y)Ψ⟩`), `norm_generator_sq` (variance `η(x,x)/2`). The domain proof uses the new
  general test `WeylSystem.mem_domain_generator_of_tendsto_inner` in `Generator.lean`: if the
  overlaps of the difference quotients at two times `s, t → 0` converge, the quotients are Cauchy.
  The derivative of `u ↦ e^{uc}` for real `u` is not a lemma here: Mathlib has it
  (`hasDerivAt_exp_smul_const`, or `((hasDerivAt_id t).ofReal_comp.mul_const c).cexp`), so sections
  C and D derive it inline. Don't add a ForMathlib wrapper for it (review of change 140).
- `SpaceAndTime/Space/VacuumCovariance.lean`: `Space.vacuumCovariance n`, `q·q' + p·p'` on
  `Space n × Space n`, with its diagonal and symmetry.

## Next steps

1. Quasi-free ⇒ regular (Dereziński Thm 9.1): `‖W(tx)Ψ - Ψ‖² = 2(1 - e^{-t²η(x,x)/4})`, then
   cyclic-subspace argument (needs `W(y)` applied to `Ψ` spanning a dense set, or restrict to the
   cyclic subspace).
2. Wick's rule (Thm 9.2): odd moments vanish, even moments are sums over pairings. With field
   operators this needs `Φ(x₂)⋯Φ(xₙ)Ψ ∈ dom Φ(x₁)`, which section D does not give (only
   `Ψ ∈ dom Φ(x)`). An easier first step is the Weyl form: `⟨Ψ, W(x₁)⋯W(xₙ)Ψ⟩` as a product of
   phases times `e^{-η(Σxᵢ, Σxᵢ)/4}`, i.e. a product of pair factors; then the moments as
   derivatives of it. Another route: show `W(y)Ψ` is in `dom Φ(x)` (the overlaps of its difference
   quotients are also explicit), then iterate.
3. Field-operator form of the uncertainty relation: restate `robertson_schrodinger_uncertainty`
   with `inner_generator_generator` (small).
4. Quasi-free states as states on `WeylAlgebra` (Physlib `ProbabilisticTheory.State` needs a
   `PartialOrder`/`StarOrderedRing` on the algebra), and GNS uniqueness: two cyclic quasi-free
   vectors with the same covariance give unitarily equivalent representations
   (`norm_linearCombination_apply_eq` is the key input).
5. Free thermal states: covariance `coth(β/2)·‖·‖²`; realise via the Araki–Woods representation
   (Thm 9.4), then Araki–Wyss for CAR.
6. Fermionic quasi-free states for `CARSystem` (Section 9.2 onward).
7. Example in the Schrödinger representation: the Gaussian ground state wavefunction.
