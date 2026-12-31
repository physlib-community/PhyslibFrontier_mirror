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

## From a scattering operator to selection

`PairChannel` gives a ket $u_p$ and a linear bra $b_p$ for
each momentum label in a complex vector space of states $H$ and its dual,
respectively. On the ordered algebraic tensor product $H\otimes H$,
`incoming` is $u_p\otimes u_r$ and `outgoing` is $b_s\otimes b_t$.
For any linear endomorphism $S$ of this pair space, `matrixElement` is
$M_S(p,r;s,t)=(b_s\otimes b_t)S(u_p\otimes u_r)$; `amplitude` restricts this
to momentum-conserving configurations.

`IsDiagonal` assumes $Qu_p=q(p)u_p$ and $b_p Q=q(p)b_p$ for a linear
one-particle generator $Q$. For `totalCharge` $T=Q\otimes I+I\otimes Q$,
`IsDiagonal.totalCharge_incoming` and `IsDiagonal.outgoing_totalCharge` give
the right and left pair eigenvalues $q(p)+q(r)$ and $q(s)+q(t)$.
Thus `IsDiagonal.matrixElement_sub` gives
$$M_{ST-TS}=[q(p)+q(r)-q(s)-q(t)]M_S.$$
`respectsCharge_of_commute` derives selection from $ST=TS$.
`commute_iff` proves the converse for selection at every conserving configuration
provided incoming pairs span, outgoing bras separate vectors, and $M_S=0$ when
$p+r\ne s+t$. This algebraic model assumes neither unitarity nor an inner product.
It does not treat distributional kernels or construct asymptotic Hilbert spaces.

## Constraints on diagonal charges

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

For a family $G_f$ of one-particle operators diagonal on these same external
states with charges $q_f$, `PairChannel.exists_squared_not_commute` gives
$[S,T_f]\ne0$ for some $f$ if one redistributing transition has nonzero
amplitude, where $T_f$ is the additive action of $G_f$.
`PairChannel.mem_allowedCharges_of_commute` puts a commuting generator's charge
in `allowedCharges` for any family with $A(x)=M_S(k(x))$.
Under the continuous-family, dense nonzero amplitude and continuous functional
assumptions above, `PairChannel.exists_squared_not_commute_of_dense` therefore
gives the same obstruction even if the redistributing configuration is a zero.

## What analyticity adds

`NontrivialAnalyticAmplitude` assumes that $U$ is an open
connected subset of a real normed parameter space, that $A$ is real analytic
there, and that $A(x_0)\ne0$ for some $x_0\in U$. These are assumptions on a
function of scattering parameters, not on a distribution including the
momentum-conservation delta function. They isolate the role of analyticity
and nontrivial scattering in Mandula's *Coleman-Mandula theorem* (Scholarpedia,
linked in the question). The following declarations are in that Lean namespace.

* `dense_ne_zero` proves that $\{x\in U:A(x)\ne0\}$ is dense in $U$ by
  analytic uniqueness. Selection hereafter is imposed only on $U$.
* For continuous $q$ and $k$ continuous on $U$ (with $V$ a topological
  additive group), `chargeDefect_eq_zero` gives $D_q(k(x))=0$ throughout
  $U$ for an allowed charge. If $k$ is continuous on $\overline U$,
  `chargeDefect_eq_zero_on_closure` extends this to $\overline U$, and
  `mem_allowedCharges_iff_on_closure` makes conservation there equivalent
  to selection on $U$. No boundary value of $A$ is required. Thus if every
  real linear functional is continuous, `exists_squared_notMem_allowedCharges`
  excludes some $q_f$ even given redistribution only as a witness in
  $\overline U$.
* Alternatively, fix a linear $f$ and assume $f(p-s)$ and $f(r-s)$ are
  real analytic on $U$. No topology on $V$ is needed.
  `squared_mem_allowedCharges_iff` proves
  $$q_f\text{ allowed}\iff f(p-s)\equiv0\quad\text{or}\quad f(r-s)\equiv0$$
  on $U$. Thus two nonzero projected transfers, even at different parameter
  values, exclude this particular charge. The product vanishes by density;
  if one factor is nonzero somewhere the other vanishes on an open set and
  hence everywhere in $U$.
* With this analyticity for every $f$, `forall_squared_mem_allowedCharges_iff`
  says all squares are allowed exactly if $s\equiv p$ or $s\equiv r$ on $U$.
  Momentum conservation fixes $t$ too. In contrast to the pointwise criterion,
  one ordering must work throughout the region.

These results do not establish analyticity for a physical S-matrix, classify
general symmetry generators, or prove the Poincaré/internal symmetry splitting
or its supersymmetric extension.
