/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.Topology
/-!

# The forward tube of complex Lorentz vectors

## i. Overview

The forward tube consists of the complex four-vectors whose imaginary part lies in the
chronological future of the origin, the open forward light cone. The real part is arbitrary.
Analytic functions of four-momenta in quantum field theory are continued into such tubes.
The backward tube consists of the negatives of the vectors in the forward tube.

The invariant square of a vector in the forward tube has a definite imaginary part whenever its
real part is a nonzero causal vector. This fixes the side from which the invariants of a
scattering process are approached.

## ii. Key results

- `Lorentz.ComplexVector.forwardTube` : the complex four-vectors with imaginary part in the
  open forward light cone.
- `Lorentz.ComplexVector.isOpen_forwardTube` : the forward tube of complex four-vectors is open.
- `Lorentz.ComplexVector.minkowskiProduct_self_im_pos_of_mem_forwardTube` : in the forward tube the
  imaginary part of the Minkowski square is positive when the real part is a nonzero future-directed
  causal vector.

## iii. Table of contents

- A. The tubes
- B. Topology
- C. The sign of the imaginary part of the Minkowski square

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  analytic continuation of the amplitudes.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]

-/

@[expose] public section

open Lorentz.Vector

namespace Lorentz

namespace ComplexVector

/-!

## A. The tubes

-/

/-- The complex four-vectors whose imaginary part is in the chronological future of the origin. -/
def forwardTube : Set ComplexVector := {p | imaginaryPart p ∈ interiorFutureLightCone 0}

/-- The complex four-vectors whose negative is in the forward tube. -/
def backwardTube : Set ComplexVector := {p | -p ∈ forwardTube}

variable {p : ComplexVector}

/-- A complex four-vector is in the forward tube exactly when its imaginary part is in the
chronological future of the origin. -/
lemma mem_forwardTube_iff : p ∈ forwardTube ↔ imaginaryPart p ∈ interiorFutureLightCone 0 :=
  Iff.rfl

/-- A complex four-vector is in the backward tube exactly when minus its imaginary part is in the
chronological future of the origin. -/
lemma mem_backwardTube_iff :
    p ∈ backwardTube ↔ -imaginaryPart p ∈ interiorFutureLightCone 0 := by
  rw [backwardTube, Set.mem_ofPred_eq, mem_forwardTube_iff, map_neg]

/-!

## B. Topology

-/

/-- The complex four-vectors with imaginary part in the open forward light cone form an open
set. -/
lemma isOpen_forwardTube : IsOpen forwardTube :=
  isOpen_interiorFutureLightCone_zero.preimage continuous_imaginaryPart

/-- The complex four-vectors with imaginary part in the open backward light cone form an open
set. -/
lemma isOpen_backwardTube : IsOpen backwardTube :=
  isOpen_forwardTube.preimage (continuous_iff_val.mpr fun μ => (continuous_val μ).neg)

/-!

## C. The sign of the imaginary part of the Minkowski square

-/

/-- The imaginary part of the Minkowski square of a four-vector in the forward tube is positive
when its real part is a nonzero four-vector in the causal future of the origin. -/
lemma minkowskiProduct_self_im_pos_of_mem_forwardTube (hp : p ∈ forwardTube)
    (hr : causallyFollows 0 (realPart p)) (hr0 : realPart p ≠ 0) :
    0 < (minkowskiProduct p p).im := by
  rw [minkowskiProduct_self_im]
  exact mul_pos two_pos
    (minkowskiProduct_pos_of_causallyFollows_of_mem_interiorFutureLightCone hr hr0 hp)

/-- The imaginary part of the Minkowski square of a four-vector in the backward tube is negative
when its real part is a nonzero four-vector in the causal future of the origin. -/
lemma minkowskiProduct_self_im_neg_of_mem_backwardTube (hp : p ∈ backwardTube)
    (hr : causallyFollows 0 (realPart p)) (hr0 : realPart p ≠ 0) :
    (minkowskiProduct p p).im < 0 := by
  rw [minkowskiProduct_self_im, mul_neg_iff]
  left
  refine ⟨two_pos, ?_⟩
  have h := minkowskiProduct_pos_of_causallyFollows_of_mem_interiorFutureLightCone hr hr0
    (mem_backwardTube_iff.mp hp)
  rwa [map_neg, neg_pos] at h

end ComplexVector

end Lorentz
