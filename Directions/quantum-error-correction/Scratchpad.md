# Quantum error correction: scratchpad

## Design

A Pauli operator on qubits labelled by `ι` is stored as a power of the imaginary unit times bit
flips times phase flips, with `phaseExponent : ZMod 4` and `xPart zPart : ι → ZMod 2`. This is the
binary symplectic form used by QECLean and Lean-QEC. The label type `ι` is general (not `Fin n`),
so that toric and surface codes can put qubits on the edges of a lattice. Everything is
computable: equalities of concrete elements, such as `pauliX 0 * pauliZ 0 ≠ pauliZ 0 * pauliX 0`
in `PauliGroup (Fin 3)`, are proved by `decide`.

Physlib has no register of qubits yet (only `Qubit = 𝓗[Fin 2]` and `Qubit.pauli μ : 𝓑(Qubit)` in
`Physlib/QuantumMechanics/HilbertSpaces/Qubit/`). We use `𝓗[ι → ZMod 2]` for the register, with one
basis state for every bit string. The labels are `ZMod 2` and not `Fin 2`, so that they have the
same type as `xPart` and `zPart` and a bit flip is an addition. `ZMod.finEquiv 2` translates a
label to the `Fin 2` of `Qubit`.

## Done

- `QuantumMechanics/PauliGroup/Basic.lean`: the structure `PauliGroup ι` with its `Group` and
  `HasDistribNeg` instances (so `-p` and `-1` make sense), the phase `imaginaryUnit` (with
  `imaginaryUnit_pow_four`, `orderOf_imaginaryUnit`, `exists_imaginaryUnit_pow_iff` and
  `mem_zpowers_imaginaryUnit_iff`), `commute_iff` and `mul_eq_neg_mul_iff` (symplectic product
  `z ⬝ᵥ x' + x ⬝ᵥ z'` equal to `0` or `1`), `commute_or_mul_eq_neg_mul`,
  `mul_self_eq_one_or_neg_one`, and the parts of powers and of products of commuting elements
  (`noncommProd_xPart` and similar). For bit strings `a b : ι → ZMod 2`: `eq_add_xPart_iff`.
- `QuantumMechanics/PauliGroup/PauliOperator.lean`: the single-qubit operators `pauliX i`,
  `pauliY i`, `pauliZ i` with their products and commutation rules, and generation
  (`eq_imaginaryUnit_pow_mul_noncommProd_pauliX_mul_noncommProd_pauliZ`,
  `closure_imaginaryUnit_pauliX_pauliZ`).
- `QuantumMechanics/PauliGroup/Center.lean`: the centre (`mem_center_iff`,
  `center_eq_zpowers_imaginaryUnit`, `natCard_center`).
- `QuantumMechanics/PauliGroup/Support.lean`: `support p : Finset ι`, the qubits with a bit flip
  or a phase flip, with `mem_support_iff`, `notMem_support_iff`, `support_eq_empty_iff` (as a
  power of `imaginaryUnit`), `support_mul_subset`, `support_mul_comm`,
  `support_mul_of_disjoint`, `support_conj`, `commute_of_disjoint_support`, and the supports of
  `1`, `imaginaryUnit`, `-p`, `p⁻¹`, `pauliX i`, `pauliY i`, `pauliZ i`. For elements
  that act on one qubit only (`p.support ⊆ {i}`): `eq_add_xPart_iff_of_support_subset_singleton`
  and `zPart_dotProduct_of_support_subset_singleton`.
- `QuantumMechanics/PauliGroup/Weight.lean`: `weight p : ℕ`, the size of the support, with
  `weight_le_card`, `weight_eq_zero_iff` (as a power of `imaginaryUnit`), `weight_mul_le`,
  `weight_mul_comm`, `weight_mul_of_disjoint`, `weight_le_weight_mul_add`, `weight_conj`, and
  the weights of the same elements (`pauliX i`, `pauliY i`, `pauliZ i` have weight `1`).
- `QuantumMechanics/PauliGroup/ToMatrix.lean`: `toMatrix : PauliGroup ι →* Matrix _ _ ℂ`, with
  rows and columns labelled by `ι → ZMod 2`, its entries (`toMatrix_apply`, and for `pauliX i`,
  `pauliY i`, `pauliZ i`), `conjTranspose_toMatrix`, `toMatrix_neg`, `toMatrix_imaginaryUnit` and
  `toMatrix_injective`.
- `QuantumMechanics/PauliGroup/RegisterRepresentation.lean`: the unitary representation
  `registerRepresentation : PauliGroup ι →* unitary 𝓑(𝓗[ι → ZMod 2])`, its action on amplitudes
  and basis states, signs and phases, `registerRepresentation_injective`,
  `isSelfAdjoint_registerRepresentation_iff` (self-adjoint exactly when `p * p = 1`),
  `registerRepresentation_mul_apply` and `registerRepresentation_one_apply` (on states), and the
  agreement of `pauliX i`, `pauliY i`, `pauliZ i` with Physlib's `Qubit.pauli` on the qubit `i`,
  from a general lemma for elements that act on one qubit only.
- `QuantumMechanics/PauliGroup/StabilizerGroup/Basic.lean`: the structure `StabilizerGroup ι`
  (extends `Subgroup (PauliGroup ι)`, with `commute'` and `neg_one_notMem'`), its `SetLike` and
  `SubgroupClass` instances, `StabilizerGroup.closure s hs h` from commuting generators (needs a
  proof of `-1 ∉ Subgroup.closure s`), `mul_self_eq_one`, `inv_eq_self`, `neg_notMem`,
  `eq_one_of_xPart_eq_zero_of_zPart_eq_zero`, `imaginaryUnit_notMem`,
  `eq_of_xPart_eq_of_zPart_eq`, `registerRepresentation_mul_self`,
  `isSelfAdjoint_registerRepresentation`.
- `QuantumMechanics/PauliGroup/StabilizerGroup/CodeSpace.lean`: `codeSpace : Submodule ℂ
  𝓗[ι → ZMod 2]` (states left unchanged by every element), `mem_codeSpace_iff`,
  `mem_codeSpace_closure_iff` (enough to check the generators),
  `registerRepresentation_apply_mem_codeSpace` (errors commuting with the group keep codewords
  codewords) and `inner_registerRepresentation_eq_zero` (an error anticommuting with an element
  maps codewords to states orthogonal to all codewords, so it is detected).
- `QuantumMechanics/HilbertSpaces/FiniteTarget/Operators.lean`: `toOperator_apply_val_eq_mulVec`,
  the action of Physlib's `FiniteHilbertSpace.toOperator` on the amplitudes of a state.

## Next steps

1. A practical test for `-1 ∉ Subgroup.closure s`, needed to build concrete codes with
   `StabilizerGroup.closure`: commuting generators that square to `1` and whose bit strings
   `(xPart, zPart)` are linearly independent over `ZMod 2`. An element of the closure is then a
   product over a subset of the generators, and only the empty product has no bit or phase flips.
2. The dimension of the code space, `2 ^ (n - r)` for `r` independent generators. This needs the
   trace of `toMatrix p`, which is `0` unless `p` is a power of `imaginaryUnit`. The projection on
   the code space is the average of the operators of the stabilizer group.
3. Syndromes: the bits recording with which stabilizers an error anticommutes
   (use `commute_or_mul_eq_neg_mul`). Errors with the same syndrome differ by a centralizer element.
4. Logical operators and distance: the centralizer of the stabilizer group, the logical operators
   as centralizer elements outside the stabilizer group (up to phase), and the distance as their
   minimum weight (`weight` is ready). A code of distance `2 * t + 1` corrects errors of weight
   at most `t`: use `weight_mul_le`.
5. CSS codes from two classical binary codes with orthogonal parity checks, built from `xPart`
   only and `zPart` only generators.
6. Examples: the Steane `[[7,1,3]]` code, then the toric and surface codes.

## Notes

- The sign in the product is `2 * (p.zPart ⬝ᵥ q.xPart).cast` in `ZMod 4`. Facts about it are
  finite checks over `ZMod 4` and `ZMod 2`, proved by `decide` inside the proofs.
- Declarations that need the product carry `[Fintype ι]` themselves; `One`, `Neg`,
  `imaginaryUnit`, `pauliX`, `pauliY`, `pauliZ` do not need it.
- The single-qubit operators are named `pauliX`, `pauliY`, `pauliZ`, not `X`, `Y`, `Z`: the
  reviewers ask for spelled-out lowerCamelCase names (Naming handbook, sections 1 and 3). No
  short notation is defined for them.
- `support` is a `Finset ι` built by filtering `Finset.univ`, so it needs `[Fintype ι]`, and
  weights of concrete elements are proved by `decide`, for example
  `(pauliX 0 * pauliZ 1 : PauliGroup (Fin 3)).weight = 2`. Lemmas about unions of supports also
  need `[DecidableEq ι]`; the weight lemmas avoid it with `classical` in the proof.
- The operators are built from matrices with Physlib's `FiniteHilbertSpace.toOperator`, a star
  algebra equivalence, so identities between them can be proved for `toMatrix` and transferred.
- On states, rewrite with `registerRepresentation_mul_apply` and `registerRepresentation_one_apply`
  instead of unfolding the coercion from `unitary 𝓑(_)`. For `(-f) x` the lemma is
  `IsNegApply.neg_apply`; `ContinuousLinearMap.mul_apply` does not exist in this Mathlib.
- `StabilizerGroup` follows Mathlib's subobject pattern (`SetLike`, `SubgroupClass`), so `mul_mem`,
  `inv_mem` and `one_mem` work for `p ∈ S` directly.
- Support and weight are in separate files because the reviewers ask for one key definition per
  file (Organization handbook, section 3).
