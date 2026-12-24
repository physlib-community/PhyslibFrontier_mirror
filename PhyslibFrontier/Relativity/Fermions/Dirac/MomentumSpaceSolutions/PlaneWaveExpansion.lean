/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.DiracOperator
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.SpinOneHalfEquiv
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
/-!

# The plane-wave expansion of a spin-1/2 wave function

## i. Overview

A one-particle state of a free spin-1/2 particle is a wave function `ψ` on an orbit of
four-momenta, such as a positive-energy mass shell. Its value at each momentum `k` is a spin state
at a fixed reference momentum `q` of the orbit. These spin states are the solutions of the Dirac
equation in momentum space at `q`, `Fermion.Dirac.momentumSpaceSolutions c m q`, for the mass `m`
and the speed of light `c`. The universal cover of the proper orthochronous Poincaré group,
`Lorentz.ISL2C`, acts on such wave functions by the induced representation
`Lorentz.ISL2C.inducedRepresentation`, with the spin representation
`Fermion.Dirac.littleGroupRep c m q` of the little group of `q`.

To see the particle in spacetime, the spin state at `k` is first carried from `q` to `k` by the
standard Lorentz transformation `L k`. The Dirac spinor `rep (L k) (ψ k)` then solves the Dirac
equation in momentum space at `k`. It is the amplitude of the plane wave of `k`. The superposition
`∑ᶠ k, SpaceTime.planeWave ℏ k x • rep (L k) (ψ k)` over the orbit is the plane-wave expansion
`Fermion.Dirac.planeWaveExpansion ℏ L ψ`, with `ℏ` the reduced Planck constant.

We prove four facts about it:

- it is linear in the wave function: the superposition principle;
- it solves the Dirac equation: the Dirac operator `Fermion.Dirac.diracOperator ℏ` sends it to
  `m * c.val` times itself;
- its chiral components solve the Klein–Gordon equation for the same mass, as every solution of
  the Dirac equation does;
- it is a Dirac spinor field. After transforming the wave function by a Poincaré transformation
  `g`, the field at the event `x` is `rep g.lorentz` applied to the old field at the event
  `g⁻¹ • x`. Here `g.lorentz` is the `SL(2, ℂ)` part of `g`.

It also determines the wave function, since plane waves of different momenta are linearly
independent.

So the plane-wave expansion turns these wave functions into solutions of the Dirac equation, and
the induced representation acts on them as on spinor fields. Different wave functions give
different solutions. On a positive-energy mass shell these
are positive-energy solutions. That every such solution is an expansion is not proved here. This is
the spin-1/2 analogue of the spin-zero expansion `Lorentz.ISL2C.planeWaveExpansion` and the
Klein–Gordon equation.

The spin states can also be taken in an equivalent spin space. For a massive particle of spin
one-half, the one-particle Hilbert space `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf`
has spin states in `ℂ²`, with the spin representation `Lorentz.Vector.spinOneHalfRepresentation`.
The equivalence `Fermion.Dirac.spinOneHalfEquiv` sends a Dirac solution at rest `(ξ, ξ)` to `ξ`.
Applied at each momentum by `Lorentz.ISL2C.inducedRepresentationCongr`, its inverse turns these
wave functions into wave functions of Dirac solutions. Their plane-wave expansions transform as
Dirac spinor fields under the induced representation on `ℂ²`. For finitely supported wave
functions with values in `ℂ²`, the expansions also solve the Dirac equation and determine the
wave function. So these wave functions give solutions of the Dirac equation, and different wave
functions give different solutions. The same statements for the square-integrable wave functions
of the one-particle Hilbert space are not proved here.

The superposition is the finite sum `∑ᶠ`, which is zero by convention when the wave function is
nonzero at infinitely many momenta. The general superposition is an integral with the
Lorentz-invariant measure on the orbit, a later step. The Dirac and Klein–Gordon equations need
finite support. So do the linearity under sums and the injectivity.

## ii. Key results

- `Fermion.Dirac.planeWaveExpansion` : the plane-wave expansion of a spin-1/2 wave function.
- `Fermion.Dirac.planeWaveExpansion_add` : the superposition principle.
- `Fermion.Dirac.diracOperator_planeWaveExpansion` : the expansion solves the Dirac equation.
- `Fermion.Dirac.dAlembertian_planeWaveExpansion` : the chiral components of the expansion solve
  the Klein–Gordon equation.
- `Fermion.Dirac.planeWaveExpansion_inducedRepresentation` : the expansion transforms as a Dirac
  spinor field.
- `Fermion.Dirac.planeWaveExpansion_inj` : the expansion determines the wave function.
- `Fermion.Dirac.planeWaveExpansion_inducedRepresentationCongr_inducedRepresentation` : wave
  functions in an equivalent spin space, such as `ℂ²`, give Dirac spinor fields.
- `Fermion.Dirac.planeWaveExpansion_inducedRepresentationCongr_spinOneHalfEquiv_symm` : the
  expansion of a wave function with spin states in `ℂ²`.
- `Fermion.Dirac.diracOperator_planeWaveExpansion_inducedRepresentationCongr` : the expansion of
  a wave function in an equivalent spin space solves the Dirac equation.
- `Fermion.Dirac.planeWaveExpansion_inducedRepresentationCongr_inj` : the expansion of a wave
  function in an equivalent spin space determines the wave function.

## iii. Table of contents

- A. The plane-wave expansion
- B. The Dirac and Klein–Gordon equations
- C. Poincaré covariance
- D. The wave function is determined by its field
- E. Wave functions in an equivalent spin space

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the remark that the Fourier transform of a wave function on a mass
  shell obeys the Klein–Gordon equation. This module is its spin-1/2 analogue.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Dirac equation, section Plane wave solutions, for superpositions of plane-wave
  solutions. <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>.
  [ref: wikipedia_dirac_equation]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.5, for the expansion
  of the Dirac field in plane waves with the spinors `u(p)`. [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.SL2C LorentzGroup
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ} {q : Lorentz.Vector}

/-!

## A. The plane-wave expansion

-/

/-- The plane-wave expansion of the spin-1/2 wave function `ψ` on the momentum orbit of the
reference momentum `q`. Here `ℏ` is the reduced Planck constant. The standard Lorentz
transformation `L k` carries the spin state `ψ k`, a solution of the Dirac equation at `q`, to the
Dirac spinor `rep (L k) (ψ k)` at the momentum `k`. At the event `x` the expansion is the
superposition `∑ᶠ k, SpaceTime.planeWave ℏ k x • rep (L k) (ψ k)`. The sum runs over the momenta
where `ψ` is not zero, and is zero by convention if there are infinitely many. -/
noncomputable def planeWaveExpansion (ℏ : ℝ) (L : Lorentz.ISL2C.StandardLorentzTransformation q)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    Dirac :=
  ∑ᶠ k : MulAction.orbit (restricted 3) q, SpaceTime.planeWave ℏ k x • rep (L k) (ψ k)

variable (ℏ : ℝ) (L : Lorentz.ISL2C.StandardLorentzTransformation q)

/-- The plane-wave expansion is the superposition of the plane waves, each with the spin state
carried to its momentum by the standard Lorentz transformation. -/
lemma planeWaveExpansion_def (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (x : SpaceTime 3) :
    planeWaveExpansion ℏ L ψ x =
      ∑ᶠ k : MulAction.orbit (restricted 3) q, SpaceTime.planeWave ℏ k x • rep (L k) (ψ k) := rfl

/-- If the wave function vanishes outside a finite set `s` of momenta, the plane-wave expansion
is the sum over `s`. -/
lemma planeWaveExpansion_eq_sum
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    {s : Finset (MulAction.orbit (restricted 3) q)} (hs : Function.support ψ ⊆ s)
    (x : SpaceTime 3) :
    planeWaveExpansion ℏ L ψ x = ∑ k ∈ s, SpaceTime.planeWave ℏ k x • rep (L k) (ψ k) := by
  refine finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.mpr fun k hk => ?_)
  rw [Function.notMem_support.mp fun h => hk (hs h), ZeroMemClass.coe_zero, map_zero, smul_zero]

/-- The superposition principle: the plane-wave expansion of the sum of two spin-1/2 wave
functions is the sum of their expansions, for wave functions that are nonzero at only finitely
many momenta. -/
lemma planeWaveExpansion_add (ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L (ψ + φ) = planeWaveExpansion ℏ L ψ + planeWaveExpansion ℏ L φ := by
  funext x
  have hfin : ∀ χ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q,
      (Function.support χ).Finite →
        (Function.support fun k : MulAction.orbit (restricted 3) q =>
          SpaceTime.planeWave ℏ k x • rep (L k) (χ k)).Finite :=
    fun χ hχ => hχ.subset fun k hk h => Function.mem_support.mp hk (by
      simp only [h, ZeroMemClass.coe_zero, map_zero, smul_zero])
  simp only [planeWaveExpansion_def, Pi.add_apply, Submodule.coe_add, map_add, smul_add]
  exact finsum_add_distrib (hfin ψ hψ) (hfin φ hφ)

/-- Multiplying the spin-1/2 wave function by the complex number `a` multiplies its plane-wave
expansion by `a`. -/
lemma planeWaveExpansion_smul (a : ℂ)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) :
    planeWaveExpansion ℏ L (a • ψ) = a • planeWaveExpansion ℏ L ψ := by
  funext x
  simp only [planeWaveExpansion_def, Pi.smul_apply, Submodule.coe_smul, map_smul, smul_finsum]
  exact finsum_congr fun k => smul_comm _ _ _

/-- The plane-wave expansion of the difference of two spin-1/2 wave functions is the difference
of their expansions, for wave functions that are nonzero at only finitely many momenta. It follows
from the superposition principle with the second wave function multiplied by `-1`. -/
lemma planeWaveExpansion_sub (ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L (ψ - φ) = planeWaveExpansion ℏ L ψ - planeWaveExpansion ℏ L φ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ,
    planeWaveExpansion_add ℏ L ψ _ hψ (hφ.subset (Function.support_const_smul_subset _ _)),
    planeWaveExpansion_smul, neg_one_smul, ← sub_eq_add_neg]

/-!

## B. The Dirac and Klein–Gordon equations

-/

variable {ℏ}

/-- The plane-wave expansion solves the Dirac equation, for a wave function that is nonzero at
only finitely many momenta. With the mass `m` and the speed of light `c`, the Dirac operator sends
the field to `m * c.val` times the field. Each plane wave has an amplitude that solves the Dirac
equation in momentum space at its momentum, by `rep_apply_mem_momentumSpaceSolutions_of_smul_eq`.
This needs a nonzero reduced Planck constant `ℏ`. -/
lemma diracOperator_planeWaveExpansion (hℏ : ℏ ≠ 0)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (hψ : (Function.support ψ).Finite) :
    diracOperator ℏ (planeWaveExpansion ℏ L ψ) =
      ((m * c.val : ℝ) : ℂ) • planeWaveExpansion ℏ L ψ := by
  have hs : Function.support ψ ⊆ hψ.toFinset := by rw [Set.Finite.coe_toFinset]
  have hφ : planeWaveExpansion ℏ L ψ =
      fun x => ∑ k ∈ hψ.toFinset, SpaceTime.planeWave ℏ (k : Lorentz.Vector) x • rep (L k) (ψ k) :=
    funext (planeWaveExpansion_eq_sum ℏ L ψ hs)
  rw [hφ]
  exact diracOperator_sum_planeWave_smul_eq_smul hℏ _ _
    fun k _ =>
      rep_apply_mem_momentumSpaceSolutions_of_smul_eq (L.smul_eq k k.2) (ψ k).2

/-- The chiral components of the plane-wave expansion solve the Klein–Gordon equation, for a wave
function that is nonzero at only finitely many momenta. The d'Alembertian of the components is
`-((m * c.val) ^ 2 / ℏ ^ 2)` times the components. Here `m` is the mass, `c` the speed of light
and `ℏ` the nonzero reduced Planck constant. It follows from the Dirac equation,
`diracOperator_planeWaveExpansion`. -/
lemma dAlembertian_planeWaveExpansion (hℏ : ℏ ≠ 0)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (hψ : (Function.support ψ).Finite) :
    SpaceTime.dAlembertian (fun y => chiralBasis.equivFun (planeWaveExpansion ℏ L ψ y)) =
      (-((m * c.val) ^ 2 / ℏ ^ 2)) •
        fun y => chiralBasis.equivFun (planeWaveExpansion ℏ L ψ y) := by
  have hs : Function.support ψ ⊆ hψ.toFinset := by rw [Set.Finite.coe_toFinset]
  have hφ : (fun y => chiralBasis.equivFun (planeWaveExpansion ℏ L ψ y)) =
      fun y => ∑ k ∈ hψ.toFinset, SpaceTime.planeWave ℏ (k : Lorentz.Vector) y •
        chiralBasis.equivFun (rep (L k) (ψ k)) := by
    funext y
    rw [planeWaveExpansion_eq_sum ℏ L ψ hs, map_sum]
    simp only [map_smul]
  have hdiff : ContDiff ℝ 2 (fun y => chiralBasis.equivFun (planeWaveExpansion ℏ L ψ y)) := by
    rw [hφ]
    exact ContDiff.sum fun k _ =>
      ((SpaceTime.contDiff_planeWave ℏ (k : Lorentz.Vector)).of_le le_top).smul contDiff_const
  exact dAlembertian_eq_of_diracOperator_eq_smul hℏ hdiff
    (diracOperator_planeWaveExpansion L hℏ ψ hψ)

/-!

## C. Poincaré covariance

-/

variable (ℏ)

/-- The plane-wave expansion is a Dirac spinor field. Transform the spin-1/2 wave function `ψ` by
the Poincaré transformation `g`, through the induced representation with the spin representation
`littleGroupRep c m q`. Its plane-wave expansion at the event `x` is `rep g.lorentz` applied to the
old expansion at the event `g⁻¹ • x`, which `g` moves to `x`. The translation phase of each
momentum is absorbed into its plane wave. The Wigner element, followed by the standard Lorentz
transformation at the new momentum, is the standard Lorentz transformation at the old momentum
followed by `g.lorentz`. -/
lemma planeWaveExpansion_inducedRepresentation (g : Lorentz.ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    planeWaveExpansion ℏ L
        (Lorentz.ISL2C.inducedRepresentation ℏ L (littleGroupRep c m q) g ψ) x =
      rep g.lorentz (planeWaveExpansion ℏ L ψ (g⁻¹ • x)) := by
  let e : Equiv.Perm (MulAction.orbit (restricted 3) q) :=
    MulAction.toPerm (toRestrictedLorentzGroup g.lorentz)
  let R : Dirac ≃+ Dirac :=
    (LinearEquiv.ofBijective (rep g.lorentz) (rep.apply_bijective g.lorentz)).toAddEquiv
  have hR (v : Dirac) : rep g.lorentz v = R v := rfl
  rw [planeWaveExpansion_def, planeWaveExpansion_def, hR, AddEquiv.map_finsum,
    ← finsum_comp_equiv e]
  congr 1
  funext k
  have hk : toRestrictedLorentzGroup g⁻¹.lorentz • e k = k := by
    rw [Lorentz.ISL2C.lorentz_inv, map_inv, MulAction.toPerm_apply, inv_smul_smul]
  have hk' : toRestrictedLorentzGroup g⁻¹.lorentz • ((e k : MulAction.orbit (restricted 3) q) :
      Lorentz.Vector) = k := congrArg Subtype.val hk
  have he : ((e k : MulAction.orbit (restricted 3) q) : Lorentz.Vector) =
      Lorentz.ISL2C.momentumAction.smul g k := by
    rw [MulAction.toPerm_apply, MulAction.orbit.coe_smul, Lorentz.ISL2C.momentumAction_smul]
  have hW : L (Lorentz.ISL2C.momentumAction.smul g k) * Lorentz.ISL2C.wignerElement L g k =
      g.lorentz * L k := by
    rw [Lorentz.ISL2C.lorentz_eq_mul_wignerElement L g k, inv_mul_cancel_right]
  simp only [Lorentz.ISL2C.inducedRepresentation_apply, Submodule.coe_smul,
    coe_littleGroupRep_apply, hk, hk']
  rw [← hR, map_smul, map_smul, he, ← mul_apply_eq_comp, ← map_mul, hW, map_mul,
    mul_apply_eq_comp, smul_smul, mul_comm, Lorentz.ISL2C.coe_translationPhase_mul_planeWave]

/-!

## D. The wave function is determined by its field

-/

variable {ℏ}

/-- The plane-wave expansion vanishes everywhere only if the spin-1/2 wave function `ψ` is zero.
This holds for a wave function that is nonzero at only finitely many momenta and a nonzero reduced
Planck constant `ℏ`. Plane waves of different momenta are linearly independent, by
`SpaceTime.forall_sum_planeWave_smul_eq_zero_iff`. So at each momentum `k` of the orbit the
amplitude `rep (L k) (ψ k)` is zero. This amplitude is the spin state `ψ k` carried to `k` by the
standard Lorentz transformation `L k`. The spinor representation `rep (L k)` is invertible, so
`ψ k` is zero. -/
lemma planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (hψ : (Function.support ψ).Finite) : planeWaveExpansion ℏ L ψ = 0 ↔ ψ = 0 := by
  have hs : Function.support ψ ⊆ hψ.toFinset := by rw [Set.Finite.coe_toFinset]
  refine ⟨fun h => funext fun k => ?_, fun h => ?_⟩
  · by_cases hk : k ∈ hψ.toFinset
    · have h₀ := (SpaceTime.forall_sum_planeWave_smul_eq_zero_iff ℏ hℏ hψ.toFinset
        Subtype.val_injective fun k => rep (L k) (ψ k)).mp
        (fun x => by rw [← planeWaveExpansion_eq_sum ℏ L ψ hs, h, Pi.zero_apply]) k hk
      exact Subtype.ext ((map_eq_zero_iff _ (rep.apply_bijective (L k)).1).mp h₀)
    · simpa using hk
  · funext x
    simp [planeWaveExpansion_def, h]

/-- A spin-1/2 wave function is determined by its plane-wave expansion. Two wave functions with
the same expansion are equal. This holds for wave functions that are nonzero at only finitely many
momenta and a nonzero reduced Planck constant `ℏ`. So different finitely supported wave functions
give different solutions of the Dirac equation. -/
lemma planeWaveExpansion_inj (hℏ : ℏ ≠ 0)
    (ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L ψ = planeWaveExpansion ℏ L φ ↔ ψ = φ := by
  rw [← sub_eq_zero, ← planeWaveExpansion_sub ℏ L ψ φ hψ hφ]
  exact (planeWaveExpansion_eq_zero_iff L hℏ (ψ - φ)
    ((hψ.union hφ).subset (Function.support_sub ψ φ))).trans sub_eq_zero

/-!

## E. Wave functions in an equivalent spin space

-/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V}

variable (ℏ)

/-- The plane-wave expansion of a wave function in an equivalent spin space is a Dirac spinor
field. Here `D` is a spin representation on the space `V`, and `e` is an equivalence of `D` with
the spin representation `littleGroupRep c m q` on the Dirac solutions. The map
`Lorentz.ISL2C.inducedRepresentationCongr ℏ L e` turns a wave function `ψ` with values in `V` into
one with values in the Dirac solutions. Transform `ψ` by the Poincaré transformation `g`, through
the induced representation of `D`. The expansion at the event `x` is then `rep g.lorentz` applied
to the old expansion at the event `g⁻¹ • x`. For spin one-half, `D` can be the representation
`Lorentz.Vector.spinOneHalfRepresentation` on `ℂ²` and `e` the inverse of `spinOneHalfEquiv`. -/
lemma planeWaveExpansion_inducedRepresentationCongr_inducedRepresentation
    (e : D.Equiv (littleGroupRep c m q)) (g : Lorentz.ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → V) (x : SpaceTime 3) :
    planeWaveExpansion ℏ L (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e
        (Lorentz.ISL2C.inducedRepresentation ℏ L D g ψ)) x =
      rep g.lorentz
        (planeWaveExpansion ℏ L (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ) (g⁻¹ • x)) := by
  rw [Lorentz.ISL2C.inducedRepresentationCongr_inducedRepresentation,
    planeWaveExpansion_inducedRepresentation]

open Lorentz.Vector (restMomentum) in
/-- The plane-wave expansion of a wave function `ψ` of spin states in `ℂ²`. Here `m` is the
nonzero mass and `c` the speed of light. The inverse of `spinOneHalfEquiv` sends the spin state
`ψ k` at each momentum `k` to the Dirac spinor `(ψ k, ψ k)` at rest, by
`coe_spinOneHalfEquiv_symm_apply`. The standard Lorentz
transformation `L k` carries it to `k`, where it is the amplitude of the plane wave of `k`. -/
lemma planeWaveExpansion_inducedRepresentationCongr_spinOneHalfEquiv_symm (hm : m ≠ 0)
    (L : Lorentz.ISL2C.StandardLorentzTransformation (restMomentum c m : Lorentz.Vector))
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) →
      EuclideanSpace ℂ (Fin 2))
    (x : SpaceTime 3) :
    planeWaveExpansion ℏ L
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (spinOneHalfEquiv c hm).symm ψ) x =
      ∑ᶠ k : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector),
        SpaceTime.planeWave ℏ k x • rep (L k) ⟨⟨(ψ k).ofLp⟩, ⟨(ψ k).ofLp⟩⟩ := rfl

variable {ℏ}

/-- The plane-wave expansion of a wave function in an equivalent spin space solves the Dirac
equation, for a wave function `ψ` that is nonzero at only finitely many momenta. Here `e` is an
equivalence of the spin representation `D` with `littleGroupRep c m q`. With the mass `m` and the
speed of light `c`, the Dirac operator sends the field to `m * c.val` times the field. This needs
a nonzero reduced Planck constant `ℏ`. -/
lemma diracOperator_planeWaveExpansion_inducedRepresentationCongr (hℏ : ℏ ≠ 0)
    (e : D.Equiv (littleGroupRep c m q)) (ψ : MulAction.orbit (restricted 3) q → V)
    (hψ : (Function.support ψ).Finite) :
    diracOperator ℏ (planeWaveExpansion ℏ L (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ)) =
      ((m * c.val : ℝ) : ℂ) •
        planeWaveExpansion ℏ L (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ) :=
  diracOperator_planeWaveExpansion L hℏ _
    (by rwa [Lorentz.ISL2C.support_inducedRepresentationCongr])

/-- A wave function in an equivalent spin space is determined by its plane-wave expansion. This
holds for wave functions `ψ` and `φ` that are nonzero at only finitely many momenta, and a
nonzero reduced Planck constant `ℏ`. Here `e` is an equivalence of the spin representation `D`
with `littleGroupRep c m q`. So finitely supported wave functions with spin states in `ℂ²` give
different solutions of the Dirac equation. -/
lemma planeWaveExpansion_inducedRepresentationCongr_inj (hℏ : ℏ ≠ 0)
    (e : D.Equiv (littleGroupRep c m q)) (ψ φ : MulAction.orbit (restricted 3) q → V)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ) =
        planeWaveExpansion ℏ L (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e φ) ↔ ψ = φ := by
  rw [planeWaveExpansion_inj L hℏ _ _ (by rwa [Lorentz.ISL2C.support_inducedRepresentationCongr])
    (by rwa [Lorentz.ISL2C.support_inducedRepresentationCongr])]
  exact (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e).toLinearEquiv.injective.eq_iff

end Dirac

end Fermion
