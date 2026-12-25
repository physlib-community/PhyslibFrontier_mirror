/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
import PhyslibFrontier
/-!

# Solution: the masses of the W and Z bosons from the Higgs vacuum

The Higgs potential is `V(Φ) = -μ² |Φ|² + λ |Φ|⁴`. In Lean the squared mass parameter `μ²` is
`P.μ2` and the quartic coupling `λ` is `P.𝓵`. The vacuum expectation value `v = √(μ² / λ)` is
`P.vacuumExpectationValue`. The vacuum is the constant Higgs field with value `(0, √(v² / 2))`.
In Lean this is `const (ofReal (P.vacuumExpectationValue ^ 2 / 2))`.

The `SU(2)` coupling `g` is `c.weakIsospinCoupling`. The `U(1)` coupling `g'` is
`c.hyperchargeCoupling`. The gauge bosons `W^1_μ, W^2_μ, W^3_μ` are `G.weakIsospinBoson 0`,
`G.weakIsospinBoson 1` and `G.weakIsospinBoson 2`. The gauge boson `B_μ` is
`G.hyperchargeBoson`. The charged `W` boson `W^+_μ = (W^1_μ - W^2_μ * Complex.I) / √2` is
`G.chargedWBoson`. The `Z` boson `Z_μ = (g W^3_μ - g' B_μ) / √(g² + g'²)` is `G.zBoson c`. The
photon `A_μ = (g' W^3_μ + g B_μ) / √(g² + g'²)` is `G.photon c`. The masses `m_W = g v / 2` and
`m_Z = √(g² + g'²) v / 2` are `c.wBosonMass v` and `c.zBosonMass v`.

The covariant derivative `D_μ Φ` of the Higgs field is `HiggsField.covariantDerivative`. The
kinetic term `(D_μ Φ)† (D^μ Φ)` of the Higgs field in the Lagrangian density is
`HiggsField.kineticTerm`. The Minkowski metric `η` has signature `(+, -, -, -)`. A complex
vector field `W^+_μ` of mass `m` has the mass term `m² W^+_μ W^{- μ}`. Here `W^-_μ` is the
complex conjugate of `W^+_μ`, so this is `m²` times the sum over `μ` of `η μ μ * ‖W^+_μ‖²`. A
real vector field `Z_μ` of mass `m` has the mass term `m² / 2 * Z_μ Z^μ`.

The lemmas are those of `Challenge.lean`, each proved from a result of the library. They
follow the derivation. The first four are the spontaneous symmetry breaking. The
next two give the mass term of the gauge bosons. The next two give the masses from the
couplings and the parameters of the potential. The last two are on the photon. The `Z` boson
and the photon are normalized as `W^3_μ` and `B_μ` are, and the vacuum does not couple to the
photon.

-/

namespace ElectroweakSymmetryBreaking

open StandardModel HiggsField HiggsVec minkowskiMatrix

/-- For a squared mass parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, the vacuum
  expectation value of the Higgs potential `P` is positive. -/
lemma vacuumExpectationValue_pos {P : Potential} (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵) :
    0 < P.vacuumExpectationValue :=
  Potential.vacuumExpectationValue_pos hμ h𝓵

/-- For a squared mass parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, a Higgs field `φ`
  and a spacetime point `x` minimize the Higgs potential `P` exactly when the squared norm of
  `φ` at `x` is half the squared vacuum expectation value. So the zero field, which every gauge
  transformation leaves unchanged, is not a minimum. -/
lemma isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two {P : Potential}
    (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵) (φ : HiggsField) (x : SpaceTime) :
    IsMinOn (fun (φ, x) => P.toFun φ x) Set.univ (φ, x) ↔
      ‖φ‖_H^2 x = P.vacuumExpectationValue ^ 2 / 2 :=
  Potential.isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two hμ.le h𝓵 φ x

/-- For a squared mass parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, the vacuum is a
  minimum of the Higgs potential `P`. The vacuum is the constant Higgs field with value
  `ofReal (P.vacuumExpectationValue ^ 2 / 2)`. -/
lemma isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two {P : Potential}
    (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵) :
    IsMinOn (fun (φ, x) => P.toFun φ x) Set.univ
      (const (ofReal (P.vacuumExpectationValue ^ 2 / 2)), (0 : SpaceTime)) :=
  Potential.isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two hμ.le h𝓵

/-- The vacuum breaks the gauge symmetry down to color and electromagnetism. For a squared mass
  parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, a generator `a` of the gauge algebra
  annihilates the vacuum of the Higgs potential `P` exactly when it is the sum of a color
  generator and a multiple of the electric charge. -/
lemma gaugeAlgebraRepresentation_ofReal_vacuumExpectationValue_sq_div_two_eq_zero_iff
    {P : Potential} (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵) (a : GaugeAlgebra) :
    gaugeAlgebraRepresentation a (ofReal (P.vacuumExpectationValue ^ 2 / 2)) = 0 ↔
      a = (a.1, 0, 0) + U1LieAlgebra.toReal a.2.2 • GaugeAlgebra.electricCharge :=
  HiggsVec.gaugeAlgebraRepresentation_ofReal_eq_zero_iff a
    (div_pos (pow_pos (Potential.vacuumExpectationValue_pos hμ h𝓵) 2) two_pos)

/-- On the vacuum of the Higgs potential `P`, the kinetic term of the Higgs field at the
  spacetime point `x` is a mass term for the electroweak gauge bosons `G` with the gauge
  couplings `c`. It gives the charged `W` boson `G.chargedWBoson` the mass term of a complex
  vector field of mass `c.wBosonMass P.vacuumExpectationValue`. It gives the `Z` boson
  `G.zBoson c` the mass term of a real vector field of mass
  `c.zBosonMass P.vacuumExpectationValue`. -/
lemma kineticTerm_toGaugeField_const_ofReal_eq_chargedWBoson_add_zBoson
    (P : Potential) (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) (x : SpaceTime) :
    kineticTerm (G.toGaugeField c) (const (ofReal (P.vacuumExpectationValue ^ 2 / 2))) x =
      c.wBosonMass P.vacuumExpectationValue ^ 2 * ∑ μ, η μ μ * ‖G.chargedWBoson x μ‖ ^ 2 +
        c.zBosonMass P.vacuumExpectationValue ^ 2 / 2 * ∑ μ, η μ μ * G.zBoson c x μ ^ 2 :=
  HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_eq_chargedWBoson_add_zBoson G c
    P.vacuumExpectationValue x

/-- With the weak isospin coupling alone, that is with `c.hyperchargeCoupling = 0`, the kinetic
  term on the vacuum of the Higgs potential `P` at the spacetime point `x` gives each of the
  three weak isospin bosons `G.weakIsospinBoson 0`, `G.weakIsospinBoson 1` and
  `G.weakIsospinBoson 2` the mass term of a real vector field of mass
  `c.wBosonMass P.vacuumExpectationValue`. -/
lemma kineticTerm_toGaugeField_const_ofReal_of_hyperchargeCoupling_eq_zero
    (P : Potential) (G : ElectroweakGaugeBosons) {c : ElectroweakCouplings}
    (hc : c.hyperchargeCoupling = 0) (x : SpaceTime) :
    kineticTerm (G.toGaugeField c) (const (ofReal (P.vacuumExpectationValue ^ 2 / 2))) x =
      c.wBosonMass P.vacuumExpectationValue ^ 2 / 2 * ∑ μ, η μ μ *
        (G.weakIsospinBoson 0 x μ ^ 2 + G.weakIsospinBoson 1 x μ ^ 2 +
          G.weakIsospinBoson 2 x μ ^ 2) :=
  HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero G hc
    P.vacuumExpectationValue x

/-- For a squared mass parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, the squared mass
  of the `W` boson at the minimum of the Higgs potential `P` is fixed by the weak isospin
  coupling and the two parameters of the potential. -/
lemma wBosonMass_vacuumExpectationValue_sq {P : Potential} (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵)
    (c : ElectroweakCouplings) :
    c.wBosonMass P.vacuumExpectationValue ^ 2 =
      c.weakIsospinCoupling ^ 2 * P.μ2 / (4 * P.𝓵) :=
  c.wBosonMass_vacuumExpectationValue_sq hμ.le h𝓵

/-- For a squared mass parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, the squared mass
  of the `Z` boson at the minimum of the Higgs potential `P` is fixed by the two gauge couplings
  and the two parameters of the potential. -/
lemma zBosonMass_vacuumExpectationValue_sq {P : Potential} (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵)
    (c : ElectroweakCouplings) :
    c.zBosonMass P.vacuumExpectationValue ^ 2 =
      (c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) * P.μ2 / (4 * P.𝓵) :=
  c.zBosonMass_vacuumExpectationValue_sq hμ.le h𝓵

/-- When the two gauge couplings are not both zero, the squares of the `Z` boson and the photon
  add up to the squares of the third weak isospin boson and the hypercharge boson, so the `Z`
  boson and the photon are normalized as those two fields are. -/
lemma zBoson_sq_add_photon_sq (G : ElectroweakGaugeBosons) {c : ElectroweakCouplings}
    (hc : c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2 ≠ 0) (x : SpaceTime)
    (μ : Fin 1 ⊕ Fin 3) :
    G.zBoson c x μ ^ 2 + G.photon c x μ ^ 2 =
      G.weakIsospinBoson 2 x μ ^ 2 + G.hyperchargeBoson x μ ^ 2 :=
  G.zBoson_sq_add_photon_sq x μ hc

/-- For a squared mass parameter `P.μ2 > 0`, a quartic coupling `P.𝓵 > 0` and a nonzero weak
  isospin coupling, the covariant derivative of the vacuum of the Higgs potential `P` vanishes
  exactly when the charged `W` boson and the `Z` boson vanish, so the photon gets no mass
  term. -/
lemma covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff {P : Potential}
    (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵) (G : ElectroweakGaugeBosons) {c : ElectroweakCouplings}
    (hc : c.weakIsospinCoupling ≠ 0) (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime) :
    covariantDerivative (G.toGaugeField c) μ
        (const (ofReal (P.vacuumExpectationValue ^ 2 / 2))) x = 0 ↔
      G.chargedWBoson x μ = 0 ∧ G.zBoson c x μ = 0 :=
  HiggsField.covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff G hc μ
    (div_pos (pow_pos (Potential.vacuumExpectationValue_pos hμ h𝓵) 2) two_pos) x

end ElectroweakSymmetryBreaking
