# Additive charges and momentum redistribution

`TwoToTwoKinematics.AllowedCharges` (library file, namespace `TwoToTwoKinematics`)
treats a diagonal selection rule relevant to Coleman–Mandula. Consider a channel
with the same one-particle charge eigenvalue function $q:V\to\mathbb R$ on all four
legs. For incoming momenta $p,r$ and outgoing momenta $s,t$ in a real vector space
$V$, kinematics imposes $p+r=s+t$. Lean stores the last two momenta as $-s,-t$.
No mass shell or dimension is required.

`chargeDefect` is $D_q=q(p)+q(r)-q(s)-q(t)$. `RespectsCharge` requires
$D_q A=0$ for a complex amplitude $A$. This is the selection rule expected from
a symmetry commuting with scattering: on charge eigenstates the two orders of
application multiply the amplitude by the incoming and outgoing total charges,
respectively (see Weinberg, *The Quantum Theory of Fields*, vol. I, §3.3).
Lean takes this equation as input, not an operator commutator.

For any family of configurations $k(x)$ and amplitudes $A(x)$, `allowedCharges`
is the real vector space of functions satisfying the rule for every $x$.
`affine_mem_allowedCharges` includes every $q(p)=f(p)+a$ for real linear $f$
and constant $a$. These include the momentum components.

For $q_f(p)=f(p)^2$, `chargeDefect_squared` gives
$$D_{q_f}=-2f(p-s)f(r-s).$$
`forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation` proves that all such
defects vanish exactly when
$(s,t)=(p,r)$ or $(r,p)$ (`IsMomentumPermutation`). In particular, when both
transfers are nonzero, a linear functional can be chosen nonzero on both.
`forall_squared_mem_allowedCharges_iff` therefore restricts nonzero amplitudes
to permutations if and only if all these charges are allowed. By
`forall_squared_mem_allowedCharges_iff_eq_top` this is also equivalent to allowing
every real charge function. Testing every square probes the entire symmetric
second moment, not just its diagonal in a fixed frame.

For a continuous family on a topological parameter space, with $V$ a topological
additive group and $A\ne0$ on a dense subset, `chargeDefect_eq_zero_of_dense`
gives $D_q=0$ everywhere for every continuous allowed $q$.
`exists_squared_notMem_allowedCharges_of_dense` then excludes at least one $q_f$
if even one configuration redistributes momentum and all linear functionals are
continuous. No continuity of the amplitude itself is assumed.

This rules out a full family of extra tensor charges under the stated scattering
conditions, not each individual quadratic charge. It does not derive density,
classify general symmetry generators, or prove the Poincaré/internal symmetry
splitting or its supersymmetric extension.
