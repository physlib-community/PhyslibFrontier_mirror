/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.Constant
/-!

# The magnetic field vector of a constant field

## i. Overview

Physlib's `ElectromagneticPotential.constantEB` is the potential of a uniform electric field `E₀`
and a uniform magnetic field, given as an antisymmetric matrix `B₀` with entries `B₀ (i, j)`.
Physlib computes its magnetic field matrix. In three dimensions the magnetic field is a vector,
with components `Bᵢ = - B₀ (i + 1, i + 2)`, the indices counted modulo 3. Here we compute this
vector, and show that it vanishes exactly when the matrix does.

## ii. Key results

All are in the namespace `Electromagnetism.ElectromagneticPotential`.

- `constantEB_magneticField` : the magnetic field of `constantEB` is the uniform vector with
  components `- B₀ (i + 1, i + 2)`.
- `constantEB_magneticField_eq_zero_iff` : this field vanishes exactly when the matrix does.
- `constantEB_magneticField_ne_zero` : this field is nonzero whenever the matrix is nonzero.

## iii. Table of contents

- A. The magnetic field vector
- B. When the magnetic field vanishes

## iv. References

* Wikipedia contributors, Electromagnetic tensor, section Definition, subsection Relationship
  with the classical fields, the magnetic field vector from the space-space components of the
  field strength. Those components are the matrix `B₀` here, and the formula there reduces to
  `Bᵢ = - B₀ (i + 1, i + 2)`.
  <https://en.wikipedia.org/wiki/Electromagnetic_tensor#Relationship_with_the_classical_fields>.
  [ref: wikipedia_electromagnetic_tensor]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 11.9 (the field-strength tensor
  and its electric and magnetic components, in Gaussian units). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

/-!

## A. The magnetic field vector

-/

/-- In three dimensions, the potential `constantEB` of a uniform field matrix `B₀` has the
uniform magnetic field with components `Bᵢ = - B₀ (i + 1, i + 2)`, the indices counted
modulo 3. -/
lemma constantEB_magneticField {c : SpeedOfLight} {E₀ : EuclideanSpace ℝ (Fin 3)}
    {B₀ : Fin 3 × Fin 3 → ℝ} {B₀_antisymm : ∀ i j, B₀ (i, j) = - B₀ (j, i)} :
    (constantEB c E₀ B₀ B₀_antisymm).magneticField c =
      fun _ _ => WithLp.toLp 2 fun i => - B₀ (i + 1, i + 2) := by
  rw [magneticField_eq_magneticFieldMatrix _ (constantEB_smooth.differentiable (by simp)),
    constantEB_magneticFieldMatrix]

/-!

## B. When the magnetic field vanishes

An antisymmetric 3 × 3 matrix is fixed by its three entries above the diagonal, which are the
components of the magnetic field up to sign.

-/

/-- In three dimensions, the magnetic field of `constantEB` at the time `t` and the point `x`
vanishes exactly when the uniform field matrix `B₀` vanishes. -/
lemma constantEB_magneticField_eq_zero_iff {c : SpeedOfLight} {E₀ : EuclideanSpace ℝ (Fin 3)}
    {B₀ : Fin 3 × Fin 3 → ℝ} {B₀_antisymm : ∀ i j, B₀ (i, j) = - B₀ (j, i)} (t : Time)
    (x : Space) :
    (constantEB c E₀ B₀ B₀_antisymm).magneticField c t x = 0 ↔ B₀ = 0 := by
  rw [constantEB_magneticField]
  refine ⟨fun h => funext fun ij => ?_, fun h => by subst h; ext; simp⟩
  have hB (k : Fin 3) : B₀ (k + 1, k + 2) = 0 := by simpa using congrArg (· k) h
  have h12 : B₀ (1, 2) = 0 := hB 0
  have h20 : B₀ (2, 0) = 0 := hB 1
  have h01 : B₀ (0, 1) = 0 := hB 2
  have hd (k : Fin 3) : B₀ (k, k) = 0 := by linarith [B₀_antisymm k k]
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [hd, h12, h20, h01, B₀_antisymm 0 2, B₀_antisymm 1 0, B₀_antisymm 2 1]

/-- In three dimensions, a nonzero uniform field matrix `B₀` gives a nonzero magnetic field at
every time `t` and point `x`. -/
lemma constantEB_magneticField_ne_zero {c : SpeedOfLight} {E₀ : EuclideanSpace ℝ (Fin 3)}
    {B₀ : Fin 3 × Fin 3 → ℝ} {B₀_antisymm : ∀ i j, B₀ (i, j) = - B₀ (j, i)} (hB₀ : B₀ ≠ 0)
    (t : Time) (x : Space) :
    (constantEB c E₀ B₀ B₀_antisymm).magneticField c t x ≠ 0 :=
  (constantEB_magneticField_eq_zero_iff t x).not.mpr hB₀

end ElectromagneticPotential

end Electromagnetism
