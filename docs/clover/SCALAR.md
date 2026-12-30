# A linear degree test and the conditional marginal that suffices

[Charts.marginals](../../Lean/Clover/MarginalCriterion.lean) is the latest sufficient condition. At each scale where the finer reading is within budget one can choose **a single ordering of the terminal links**. Change straight transport to predicted transport in that order. Estimate a weighted variation of the joint projected density before and after each change. Equation (6) below is sufficient. An alternative uses integrals of gauge-invariant circuits. These reductions are checked. The estimates for the interacting law remain open.

Use the [reflection notation](REFLECTION.md). Write $F=F_0$ for the exact terminal density, $Z=\int F\ne0$, $E$ for the number of terminal links, $\beta$ for terminal coupling and $S=\sigma\beta$. Use product Haar probability. The clover application uses the specified even grids, sufficiently large level, $S\ge1024$ and a positive starting depth. Set

$$
 q(g)=1-d(g)/2,\quad d(g)=1-\tfrac12\Re\ \mathrm{tr}\ g,\qquad
 m=\lceil 2\mathrm e\ \beta+10S\rceil.
$$

## 1. Why degree proportional to the coupling suffices

At fixed $\sigma>0$, the following test uses degree $O(\beta)$ per link. It improves both the degree and the eventual variation estimate in [the initial argument](CANCELLATION.md).

```math
 B_0=\iint F(V)\overline{F(W)}\prod_e q(V_eW_e^{-1})^m\,dV\,dW
       \ \le\ e^{S/4}|Z|^2. \tag{1}
```

The [direct test, signed sum or maximum increment](../../Lean/Clover/DegreeOptions.lean) all use this degree. The step from (1) to the cap price works as follows.

The [unit tensor identity](../../Lean/Clover/DegreeSlots.lean) and Cauchy–Schwarz give $e^{S/8}|Z|$ as a bound for the absolute integral against $F$ of a product of $m$ factors $q(V_eY_{e,i}^{-1})$ per link. All the targets may be different. To keep just $p_e\le m$ copies with target $W_e$, [fill the other slots](../../Lean/Clover/DegreeSplit.lean) with the same auxiliary $Y_e$ on that link and integrate over the auxiliary field. This gives a factor independent of $V$ by Haar invariance. Its [lower bound](../../Lean/Clover/DegreeSpare.lean) is $e^{-S/8}$ since $0\le q\le1$ and the larger old degree has sufficient integrated mass. Hence [every lower product](../../Lean/Clover/DegreeLower.lean) has bound $e^{S/4}|Z|$.

Use the [positive series](../../Lean/Clover/DegreePoisson.lean)

```math
  e^{-\beta d(g)}=e^{-2\beta}\sum_{i\ge0}\frac{(2\beta)^i}{i!}q(g)^i .
```

For $0\le x\le 2\beta$ the omitted part of the exponential series is at most $\exp(-m+\mathrm e x)\le e^{-10S}$ by [exponential tilting](../../Lean/Clover/DegreeRemainder.lean). The product error is at most $E e^{-10S}\le e^{-8S}$. The retained [weights sum to at most one](../../Lean/Clover/DegreeProduct.lean), so [summing the lower moments](../../Lean/Clover/DegreeRead.lean) costs no dimension factor.

Write $J$ for the incoming density at the last step, $M_-=\int |J|$, $L=\int|F|$, and $K$ for the actual normalized kernel so that $`F(V)=\int J(U)K(U,V)\,dU`$. Its normalizing denominator is at least $e^{-S/8}$. The preceding bounds give the [uniform convolution estimate](../../Lean/Clover/DegreeKernel.lean)

```math
  \sup_U\left|\int K(U,V)F(V)\,dV\right|
     \le e^{3S/8} P,\qquad P=|Z|+e^{-8S}L .
```

[Absolute integrability](../../Lean/Clover/DegreeDual.lean) permits replacing the conjugate factor in $\int |F|^2$ by the last push. This gives [the square estimate](../../Lean/Clover/DegreeSquare.lean)

```math
   L^2\le\int |F|^2\le e^{3S/8}P M_- . \tag{2}
```

Let $I$ denote the capped density, $T=\int |I|$ and $Z_c=\int I$. Under the [recorded history and route hypotheses](../../Lean/Clover/DegreeRecord.lean), $M_-\le4e^{S/2}T$ and $`\|F-I\|_1\le e^{-4S}T`$. In particular $T/2\le L\le2T$. Combining with (2) gives $T\le16 e^{7S/8}P\le \frac12 e^S P$. [Absorbing both errors](../../Lean/Clover/DegreeTrade.lean) using $|Z|\le |Z_c|+e^{-4S}T$ yields

```math
   T\le e^S |Z_c|,\qquad Z_c\ne0. \tag{3}
```

Indeed $T=0$ would give $L=0$ and contradict $Z\ne0$. See [the last-step theorem](../../Lean/Clover/DegreeCap.lean).

[The grid estimates](../../Lean/Clover/DegreeUniform.lean) include the normalization, degree comparison and link-count bounds for all sufficiently large levels at fixed positive grid parameters and $\mathrm{faces}(R)\le648$. [Charts.linear_degree](../../Lean/Clover/DegreeCriterion.lean) places the test on the common meshes. The sharp full-history row estimates are separate hypotheses.

## 2. A finite family of real probes

Take the [five real coordinates](../../Lean/Clover/ReplicaBasis.lean)

```math
 u(g)=2^{-1/2}(1,\Re g_{00},\Im g_{00},\Re g_{01},\Im g_{01}).
```

They have norm one and inner product $q(gh^{-1})$ at $g,h$. For $`p\in\{0,\ldots,m\}^5`$, let $N_p$ count words of length $m$ with those multiplicities and put

```math
 a_p(g)=\sqrt{N_p}\prod_{i=0}^4 u_i(g)^{p_i}.
```

Invalid counts give zero. [Grouping words with the same counts](../../Lean/Clover/SlotHistogram.lean) gives $\sum_p a_p(g)a_p(h)=q(gh^{-1})^m$. In particular $|a_p|\le1$. Use a separate count vector on each link and set $w_p(X)=\prod_e a_{p_e}(X_e)$. For a measurable observation $T$ and signed input $J$, put

```math
 v_p(T,J)=\int w_p(TV)J(V)\,dV,\qquad
 C(T,J)=\sum_p |v_p(T,J)|^2 .
```

The [energy is unchanged](../../Lean/Clover/SlotExact.lean). The [number of indices](../../Lean/Clover/SlotCount.lean) including zero coordinates is $(m+1)^{5E}$. [Eventually](../../Lean/Clover/SlotUniform.lean) both this and $E$ are at most $e^{S/64}$. Hence $|v_p(\mathrm{id},F)|\le e^{S/16}|Z|$ for all $p$ suffices for (1).

Alternatively at scale $j<n$ put $T=T_j\circ P_j$, $U=T_{j+1}$, $J=F_{j+1}$ using the true prediction $P_j$. Then $A_j=C(T,J)$ and $B_{j+1}=C(U,J)$. It suffices to show the one-sided inequality

```math
   |v_p(T,J)|\le |v_p(U,J)|+e^{S/32}|Z|\quad\text{for every }p. \tag{4}
```

Require it either at every maximizing $j<n$ or at every $j<n$ with $B_{j+1}\le e^{S/4}|Z|^2$. The [sum of squares](../../Lean/Clover/SlotScalar.lean) then gives

```math
 A_j\le (1+e^{-S/16})B_{j+1}+2e^{9S/64}|Z|^2 .
```

If (1) failed, [the microscopic bound and finite order](../../Lean/Clover/SlotFrontier.lean) give a maximizing scale or a crossing with $B_j>e^{S/4}|Z|^2$ and $B_{j+1}\le B_j$. In either case the [dissipation inequality](../../Lean/Clover/TwinSaving.lean) gives $B_j\le |Z|^2+C_r(A_j-B_j)$ with $0\le C_r\le e^{S/32}$. Since $C_re^{-S/16}\le1/2$, [absorption](../../Lean/Clover/SlotAbsorb.lean) contradicts the crossing. See [the proof by contradiction](../../Lean/Clover/SlotAlarm.lean) and [Charts.scalar](../../Lean/Clover/SlotCriterion.lean). There is no summation over the refinement depth in this argument.

## 3. Closing the probes and removing exact zeros

[Both paths lift the same site rotations](../../Lean/Clover/SlotAction.lean), including the fallback in the predictor. The [actual signed histories](../../Lean/Clover/SlotSymmetry.lean) are gauge invariant. Thus in the signed integral we may replace $w_p(X)$ by its [average over site frames](../../Lean/Clover/SlotAverage.lean) $`\bar w_p(X)=\int w_p(g\cdot X)\,dg`$, with [no change in value](../../Lean/Clover/SlotInvariant.lean). This remains true of fields mixing the two readings on any subset of links.

Use [fixed coordinate paths](../../Lean/Clover/SlotClosed.lean) from the origin and let $C_x(U)$ be the straight reading's transport along such a path to $x$. Replace $X_e$ for $e=(x,i)$ by

```math
   C_x(U)X_e C_{x+\hat i}(U)^{-1}.
```

These are based circuits transforming by common conjugation at the origin. Applying $\bar w_p$ gives the same value by invariance. During a single replacement only one such circuit changes, since the connectors are held fixed. [The circuit test](../../Lean/Clover/SlotProbe.lean) bounds the change of the signed integral by $e^{S/64}|Z|$ for each edge and each subset already changed. Summing at most $E$ changes proves (4). [Charts.circuits](../../Lean/Clover/CircuitCriterion.lean) also admits the direct terminal bound in §2 with these gauge averages.

There is an exact [center selection rule](../../Lean/Clover/CircuitParity.lean). Change the sign of the site frame on any set of sites. Across its cut add the four nonconstant exponents $p_{e,1}+\dots+p_{e,4}$ on every crossing link. If the sum is odd the average vanishes identically. [Only indices passing every sign check need testing](../../Lean/Clover/CircuitSelection.lean). Passing does not imply a nonzero integral. These probes may couple many blocked circuits and involve degrees growing with the coupling. The [Wilson square-pair result](../wilson/WILSON.md) does not supply their estimates.

## 4. One ordered family of conditional marginals

For a single link the exact [squared displacement](../../Lean/Clover/CircuitModulus.lean) is

```math
   \sum_p |a_p(g)-a_p(h)|^2=2-2q(gh^{-1})^m\le m d(gh^{-1}).
```

If fields $X,Y$ differ only at edge $e$, the difference of any product probe is therefore at most $\min(2,\sqrt{m d(X_eY_e^{-1})})$. The [same bound](../../Lean/Clover/CircuitLipschitz.lean) holds after frame averaging.

At a given scale change the straight field to the predicted one in any order. For one step let $X(V),Y(V)$ denote the adjacent hybrid fields, $Q(V)=(X(V),Y(V))$, and $H$ product Haar on the input. Define

```math
 D_e=\int \min(2,\sqrt{m\,d(X_e(V)Y_e(V)^{-1})})\,
       \big|\mathbb E_H[J\mid \sigma(Q)]\!(V)\big|\,dH(V). \tag{5}
```

The expectation is of the **complex density under Haar**. The probe difference is a bounded measurable function of $Q$. [Conditioning the density first](../../Lean/Clover/CircuitCondition.lean) leaves the integral unchanged, so [each absolute change](../../Lean/Clover/CircuitDominance.lean) is bounded by the same $D_e$ for all $p$. This retains cancellation in the variables lost by $Q$. Cancellation in the observed pair can still be lost.

At each $j<n$ with $B_{j+1}\le e^{S/4}|Z|^2$ it suffices that **some** permutation of the links satisfies

```math
                 \sum_e D_e\le e^{S/32}|Z| . \tag{6}
```

Each term uses its own adjacent pair along this permutation. [Telescoping](../../Lean/Clover/CircuitOrder.lean) proves (4). The [resulting criterion](../../Lean/Clover/CircuitRation.lean) requires only one permutation at such a scale, with no simultaneous requirement on all other subsets. This is a sufficient estimate. Failure of (6) would leave the signed tests available.

## 5. What remains

[MarginalLate](../../Lean/Clover/MarginalAfter.lean) allows a choice between the circuit test and (6) per shape. It retains the tracked histories, late chart rows and final correction, along with the [count and deficit](PRECISION.md) tests on the same arbitrarily fine meshes. Under those hypotheses [Charts.marginals](../../Lean/Clover/MarginalCriterion.lean) yields the construction for the selected level and the gap implication conditional on visibility. The theorem supplies arbitrarily large candidate levels, without establishing these hypotheses at one of them. In particular neither (6) nor the signed alternative is proved for the full interacting history.
