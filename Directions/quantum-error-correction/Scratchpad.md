# Quantum error correction: scratchpad

## Design

A Pauli operator on qubits labelled by `ι` is stored as a power of the imaginary unit times bit
flips times phase flips, with `phaseExponent : ZMod 4` and `xPart zPart : ι → ZMod 2`. This is the
binary symplectic form used by QECLean and Lean-QEC. The label type `ι` is general (not `Fin n`),
so that toric and surface codes can put qubits on the edges of a lattice. Everything is
computable: equalities of concrete elements, such as `pauliX 0 * pauliZ 0 ≠ pauliZ 0 * pauliX 0`
in `PauliGroup (Fin 3)`, are proved by `decide`.

Physlib has no register of qubits yet (only `Qubit = 𝓗[Fin 2]` and `Qubit.pauli μ : 𝓑(Qubit)` in
`Physlib/QuantumMechanics/HilbertSpaces/Qubit/`). The natural register is `𝓗[ι → Fin 2]`.

## Done

- `QuantumMechanics/PauliGroup/Basic.lean`: the structure `PauliGroup ι` with its `Group` and
  `HasDistribNeg` instances (so `-p` and `-1` make sense), the phase `imaginaryUnit`,
  `commute_iff` and `mul_eq_neg_mul_iff` (symplectic product `z ⬝ᵥ x' + x ⬝ᵥ z'` equal to `0` or
  `1`), `commute_or_mul_eq_neg_mul`, `mul_self_eq_one_or_neg_one`, and the single-qubit
  operators `pauliX i`, `pauliY i`, `pauliZ i` with their products and commutation rules.
- `QuantumMechanics/PauliGroup/Support.lean`: `support p : Finset ι`, the qubits with a bit flip
  or a phase flip, with `mem_support_iff`, `notMem_support_iff`, `support_eq_empty_iff`,
  `support_mul_subset`, `support_mul_comm`, `support_mul_of_disjoint`, `support_conj`,
  `commute_of_disjoint_support`, and the supports of `1`, `imaginaryUnit`, `-p`, `p⁻¹`,
  `pauliX i`, `pauliY i`, `pauliZ i`.
- `QuantumMechanics/PauliGroup/Weight.lean`: `weight p : ℕ`, the size of the support, with
  `weight_le_card`, `weight_eq_zero_iff`, `weight_mul_le`, `weight_mul_comm`,
  `weight_mul_of_disjoint`, `weight_le_weight_mul_add`, `weight_conj`, and the weights of the
  same elements (`pauliX i`, `pauliY i`, `pauliZ i` have weight `1`).

## Next steps

1. Generation: every element is `imaginaryUnit ^ k` times a product of `pauliX i` and `pauliZ i`,
   so the `pauliX i`, `pauliZ i` and `imaginaryUnit` generate the group. The centre is the four
   phases. Then restate `support_eq_empty_iff` and `weight_eq_zero_iff` as "the element is a
   power of `imaginaryUnit`"; today they say `p.xPart = 0 ∧ p.zPart = 0`.
2. Representation on the register `𝓗[ι → Fin 2]`: a group homomorphism into the unitaries of
   `𝓑(𝓗[ι → Fin 2])`, faithful, agreeing with Physlib's `Qubit.pauli` for a single qubit.
3. Stabilizer codes: a structure for a commuting subgroup that does not contain `-1`. Its code
   space is the joint `+1` eigenspace (needs step 2), of dimension `2 ^ (n - r)` for `r`
   independent generators.
4. Syndromes: the bits recording with which stabilizers an error anticommutes
   (use `commute_or_mul_eq_neg_mul`). Errors with the same syndrome differ by a centralizer element.
5. Logical operators and distance: the centralizer of the stabilizer group, the logical operators
   as centralizer elements outside the stabilizer group (up to phase), and the distance as their
   minimum weight (`weight` is ready). A code of distance `2 * t + 1` corrects errors of weight
   at most `t`: use `weight_mul_le`.
6. CSS codes from two classical binary codes with orthogonal parity checks, built from `xPart`
   only and `zPart` only generators.
7. Examples: the Steane `[[7,1,3]]` code, then the toric and surface codes.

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
- Support and weight are in separate files because the reviewers ask for one key definition per
  file (Organization handbook, section 3).
