/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Particles.StandardModel.HiggsBoson.Basic
/-!

# The Higgs field as a function on spacetime

## i. Overview

Physlib's `HiggsField.toHiggsVec` is the Higgs field as a function from spacetime to Higgs
doublets. Derivatives of the Higgs field are derivatives of this function. This file gives the
function for a constant Higgs field and for a sum of two Higgs fields. With these lemmas, results
on derivatives of the Higgs field do not depend on how `HiggsField.toHiggsVec` is defined.

## ii. Key results

- `HiggsField.toHiggsVec_apply` : the value of the function at a spacetime point.
- `HiggsField.toHiggsVec_const` : a constant Higgs field is a constant function on spacetime.
- `HiggsField.toHiggsVec_add` : the function of a sum of two Higgs fields is the sum of their
  functions.

## iii. Table of contents

- A. The Higgs field as a function on spacetime

## iv. References

* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons, with a scalar doublet field on spacetime and a constant vacuum
  expectation value. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the Higgs doublet as a field on spacetime, and its constant vacuum
  expectation value). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace StandardModel

namespace HiggsField

/-!

## A. The Higgs field as a function on spacetime

-/

/-- The Higgs field `Φ`, as a function on spacetime, has the value of `Φ` at the spacetime point
  `x`. -/
@[simp]
lemma toHiggsVec_apply (Φ : HiggsField) (x : SpaceTime) : Φ.toHiggsVec x = Φ x := rfl

/-- The constant Higgs field with value `φ` is, as a function on spacetime, the constant function
  with value `φ`. -/
@[simp]
lemma toHiggsVec_const (φ : HiggsVec) : (const φ).toHiggsVec = fun _ => φ := rfl

/-- The sum of two Higgs fields is, as a function on spacetime, the sum of the two functions. -/
@[simp]
lemma toHiggsVec_add (Φ Ψ : HiggsField) :
    (Φ + Ψ).toHiggsVec = Φ.toHiggsVec + Ψ.toHiggsVec := rfl

end HiggsField

end StandardModel
