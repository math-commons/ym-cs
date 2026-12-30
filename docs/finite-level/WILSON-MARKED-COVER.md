# Uniform clearing of physical Wilson products

Take the actual signed panel and its chronological Gram matrices. This note controls the deviation from **one** for products of normalized fundamental traces on the retained terminal fiber. It keeps the ratios complex and uses the signed inherited activities. It does not establish a nonzero integrated continuum expectation.

## 1. Bounds

Write $n$ for the total input length, $J\ge1$ for the number of integrations, $\beta_0=\beta\ell^J$, and $v$ for the dimensionless terminal chart angle. Let $\mathcal U$ be the product-marked signed push and $\mathcal J$ the unmarked one, evaluated at $\exp_t v$ in the same chart. Pay the Gram pairs designated as unclaimed directly and assign each claimed off-diagonal pair a clearing interval from its trace. Include the diagonal once in the rate,

```math
 r=\tfrac32\sum_{u=0}^{J-1}\sum_{i,j}
       \mathbf1_{\{i=j\ \mathrm{or}\ (i,j)\ \mathrm{claimed}\}} A^u_{ij}.
```

For instance, for several traces one can claim all pairs within traces and pay all others directly. The multiplier $e^r$ is real, positive and independent of $v$.

With the geometry and thresholds below, [the ratio bound](../../Lean/FiniteLevel/LoopMarkedCoverRatio.lean) is

```math
 \left| e^r\,\mathcal U/\mathcal J - 1 \right|
 \le \exp Q(v)-1,\qquad
 Q(v)= C_v \frac{n}{\ell^J}\|v\|+C_p\frac n{\beta_0}.
\tag{C1}
```

Let $G=2(D_2+D_4)\ell w$, so $g=G/\beta_0$ is the absolute Gram row fee in (G2). Put $d\ge2$, $F=4d\ell w$, $c_d=3(4d)^2/2$, $\rho=$ `gain` of the setup. The [explicit coefficients](../../Lean/FiniteLevel/LoopMarkedCoverCheap.lean) are

```math
 \begin{aligned}
 C_v&=F(13\log d/2+2),\\[0pt]
 C_p&=G c_d(39\log d/2+4 e^{-a})+
                  4d(2D_4+\rho)\ell w .
 \end{aligned}
```

The term with $D_4$ uses $\beta\ge1$. All quantities on the right are independent of depth and length for a fixed setup and fixed separation parameter $a$. The term in $n/\ell^J$ is the stationary terminal filler. It vanishes at the identity. The prices can be large.

## 2. Clearing bill

The filler price at each slot is $`P=\|v\|F/\ell^J`$. Indeed its incoming matrix price at the last step is $w/\ell^{J-1}$ per entry. [Substitution through the actual last sheet](../../Lean/FiniteLevel/LoopMarkedCoverChart.lean) preserves the absolute norm and the source has zero constant term. [A nonconstant monomial](../../Lean/FiniteLevel/LoopMarkedCoverRadial.lean) gives at least one factor $`\|v\|`$. The $4d$ tags then give [the stated per-slot bound](../../Lean/FiniteLevel/LoopMarkedCoverRadius.lean).

Require multiplicity at most $B$ in [the projected coordinate sense](../../Lean/FiniteLevel/LoopMarkedMultiplicity.lean), allowing an assignment of an axis to each slot. Let $\mu>0$. At scale $u$ require

```math
 \begin{aligned}
 x\in I_{ij}&\ \Longrightarrow\ \mu\Delta_u(x,i)\le K+\sigma\Delta_u(i,j),\\[0pt]
 (i,j)\text{ unclaimed}&\ \Longrightarrow\ a+u\le \sigma\Delta_u(i,j).
 \end{aligned}\tag{C2}
```

Take singleton diagonal intervals and the two endpoints for an unclaimed pair. Let
$D=1+3B e^K|\mathrm{siteFee}(\ell,\mu)|$, using the [finite uniform grid shell price](../../Lean/FiniteLevel/LoopMarkedCoverShell.lean).
The input multiplicity after $h=J-1-u$ parentings is at most $B\ell^h$. In the interval sum at $x$, [trade the reach inequality](../../Lean/FiniteLevel/LoopMarkedCoverSpread.lean) against (G2), leaving a shell factor $e^{-\mu\Delta_u(x,i)}$ to sum over $i$. Thus

```math
 |A^u_{xx}|+\sum_{i,j:x\in I_{ij}}|A^u_{ij}|\ \le D\ell^h g .
```

The [chronological summation](../../Lean/FiniteLevel/LoopMarkedCoverCharge.lean) uses
$\sum_{u=0}^{J-1}(u+2)\ell^{J-1-u}\le3\ell^J$ and $\sum_{u=0}^{J-1}e^{-u}\le2$. The weighted cost of all intervals containing a given site is at most $M=P+3c_dD\ell^Jg$. The total cost of unclaimed quadratic packets is at most $2c_dn e^{-a}g$.

Assign level zero to fillers and $u+1$ to scale $u$. At any single level the sum of costs of bodies containing a fixed slot is at most $P+3c_dg$ by (G2) and symmetry. If an earlier or simultaneous body intersects a later interval, [charge the intersection](../../Lean/FiniteLevel/LoopMarkedCoverSwap.lean) once for every common slot. This overcounts in the safe direction and gives the weight $u+2$. After [summing the activation debts](../../Lean/FiniteLevel/LoopMarkedCoverDebt.lean), their total is at most

```math
     13nM(P+3c_dg)+2(nP+2c_dn e^{-a}g).
```

The conditions $2M\le\log d$ and $3g/2\le1$ give (G4). [Independent coarse-temperature and depth thresholds](../../Lean/FiniteLevel/LoopMarkedCoverRoom.lean) suffice, uniformly for $`\|v\|\le b\le1`$, since $\ell^Jg=G/\beta$ and $F/\ell^J\to0$.

For the deviation, [subtract the empty activation](../../Lean/FiniteLevel/LoopMarkedCoverDifference.lean) before taking absolute values. The remaining activation series costs at most $e^{\sum\mathrm{debt}}-1$. [Add the inherited activities](../../Lean/FiniteLevel/LoopMarkedCoverCorrection.lean) with exponent equal to the sum of their absolute prices from (P3). Concretely this contributes at most

```math
   \frac{4dn}{\beta_0}\bigl(2D_4/\beta+\rho\bigr)\ell w.
```

The empty amplitude is [exactly one](../../Lean/FiniteLevel/LoopMarkedCoverSigned.lean) for every product of traces. Substituting $M\le\frac12\log d$ gives (C1). The linear dependence on $n$ here matters because a bound exponential in the number of ordinary color paths would swamp the clearing gain.

## 3. One test on the starting contours

Use the input edge bases $z_i$ and the periodic $\ell^1$ distance $d_0$. Suppose the assigned clearing sets satisfy, for some $\kappa\ge0$ and $\alpha>0$,

```math
 \begin{aligned}
 x\in I_{ij}&\ \Longrightarrow\ \mu d_0(z_x,z_i)\le\kappa+\sigma d_0(z_i,z_j),\\[0pt]
 (i,j)\text{ unclaimed}&\ \Longrightarrow\ \alpha\le \sigma d_0(z_i,z_j)/\ell^J.
 \end{aligned}\tag{C3}
```

The [actual parent estimate](../../Lean/FiniteLevel/LoopMarkedCoverGrid.lean) incurs a distance error at most six in the rescaled grid. Since $\ell\ge2$, after $h$ parentings the error is at most twelve and the [extra rescaling in the Gram metric](../../Lean/FiniteLevel/LoopMarkedCoverDescend.lean) leaves

```math
       |\Delta_u(i,j)-d_0(z_i,z_j)/\ell^{h+1}|\le6.
```

This proves (C2) with

```math
 K=\kappa+6(\mu+\sigma),\qquad
 a=\begin{cases}\alpha-6\sigma&\alpha\ge1,\\[0pt]
 2\log\alpha-6\sigma&0<\alpha<1.\end{cases}
```

Indeed $\ell^u\alpha\ge\alpha+u$ in the first case. The second uses $2\log(\ell^u\alpha)\le\ell^u\alpha$ and $2\log\ell\ge1$. Thus the separation penalty can grow as $\alpha^{-2}$ at short distances. [The geometric reduction](../../Lean/FiniteLevel/LoopMarkedCoverGeometryIn.lean) uses no probabilistic conditions.

[PairSum.from_input](../../Lean/FiniteLevel/LoopMarkedCoverInput.lean) takes the actual panel output, available for $\mathrm{tagCost}(d,B)$ within the common schedule budget, together with (C3), $0<b\le1$, $\mu>0$, $\ell\ge2$, nonnegative matrix budget, and the terminal [Ready](../../Lean/FiniteLevel/LoopMarkedPlanCost.lean) and [Room](../../Lean/FiniteLevel/LoopMarkedCoverRoom.lean) thresholds. The [returned history and exact Gram list](../../Lean/FiniteLevel/LoopMarkedCoverResult.lean) work simultaneously for all angles $`\|v\|\le b`$. The ratio has a nonzero denominator there. This is a statement about the one real chart at the end of a retained schedule. The setup, including its angular scale, is fixed before sending the depth to infinity.

## 4. Scope of the lower bound

[Summing absolute rows](../../Lean/FiniteLevel/LoopMarkedCoverRate.lean) gives $|r|\le\frac32 Jng$. Hence

```math
    |\mathcal U/\mathcal J|\ \ge\ (2-e^{Q(v)})\,e^{-3Jng/2}.
\tag{C4}
```

The [lower bound](../../Lean/FiniteLevel/LoopMarkedCoverFloor.lean) is useful for $Q(v)<\log 2$. In particular, [the signed pushed numerator at the identity](../../Lean/FiniteLevel/LoopMarkedCoverSignal.lean) is nonzero if $C_p n/\beta_0<\log 2$. For bounded physical length $n/\beta_0$ and $\ell$ fixed the rate loss here is at most polynomial in $\ell^J$. There is no sign or nonvanishing claim after the final signed integral over terminal fields. A depth-independent bound is insufficient for a limit. One still needs control of differences under chart and depth changes, compatibility of the Gram subtraction with a physical normalization, and a terminal and discarded-window estimate for the marked observable at that normalization.

## 5. Matching the factors, including for a pair of traces

For each single contour and fixed plan with actual rows let $\lambda(C)$ denote the rate with all pairs claimed. [The whitening form and tangent](../../Lean/FiniteLevel/LoopMarkedCoverMatchUnique.lean) are unique. The former follows from polarization of the given second derivative. The latter uses equality of matrix readings on the entire physical high box at that step. Thus [following any two fixed slots](../../Lean/FiniteLevel/LoopMarkedCoverMatchAlign.lean) through one plan gives identical Gram entries even if tag multiplicities, prices or other slots differ. This holds for the same plan, including its stationary maps. It says nothing about independence of the blocking scheme.

Consequently $\lambda(C)\ge0$ by [squaring the sum of the one-color tangents](../../Lean/FiniteLevel/LoopMarkedCoverMatchPositive.lean). If two traces $C,D$ satisfy (C3), with all within-trace pairs claimed and all across-trace pairs paid directly, [the paired rate](../../Lean/FiniteLevel/LoopMarkedCoverMatchSplit.lean) equals $\lambda(C)+\lambda(D)$ exactly. Both terms are the same ones obtained by treating the two traces separately. [The interior and crossing construction](../../Lean/FiniteLevel/LoopMarkedCoverDualCombined.lean) gives these choices whenever $\mu\le\sigma$ and the two traces have the same reach constants and the stated separation. The [joint construction](../../Lean/FiniteLevel/LoopMarkedCoverMatchAvailable.lean) uses a common multiplicity budget at least the sum of the two input budgets. This permits the same constants in (C1) for both solos and their pair.

Apply (C1) at a common angle and separation parameter to the three readings. Write $A=Q_C(v)$, $B=Q_D(v)$, so $Q_{CD}(v)=A+B$. For $A,B<\log2$ the solo pushes are nonzero. The unrenormalized conditional quotient satisfies

```math
 \left| \frac{\mathcal U_{CD}\mathcal J}{\mathcal U_C\mathcal U_D}-1\right|
 \le \frac{2(e^{A+B}-1)}{(2-e^A)(2-e^B)} .
\tag{C5}
```

Indeed [the factors cancel](../../Lean/FiniteLevel/LoopMarkedCoverMatchQuotient.lean). The product of the normalized solos differs from one by at most $e^{A+B}-1$ and has modulus at least $(2-e^A)(2-e^B)$. This is [a bound on the actual quotient](../../Lean/FiniteLevel/LoopMarkedCoverMatchTriplet.lean) before the terminal integral. It does not assert factorization or a vanishing interaction at fixed positive perimeter.

## 6. Which physical contours and which schedule

[The same selected schedule](../../Lean/FiniteLevel/LoopMarkedCoverTestsScheme.lean) handles the following two families on an arbitrary rectangular input torus. Write $s$ for a positive integer side, and $b_\perp$ for the shortest periodic distance between the two basepoints in the specified transverse coordinate. In both cases **any** $\alpha$ with $0<\alpha\le\sigma b_\perp/\ell^J$ works. Neither family requires alignment with the blocks.

* Two parallel winding circles in one coordinate direction, with arbitrary basepoints and a distinct transverse coordinate. The [metric on a single circle](../../Lean/FiniteLevel/LoopMarkedCoverCircleWind.lean) is the cyclic link-index distance. The chosen hull is the closed cyclic ball about the first slot of radius the distance to the second. It contains the shorter arc, so [the required cancellation](../../Lean/FiniteLevel/LoopMarkedCoverCircleArc.lean) holds. Each circle has multiplicity one and takes $\mu=\sigma$, $\kappa=0$. The joint quotient is [wind_quotient](../../Lean/FiniteLevel/LoopMarkedCoverMatchWinding.lean).
* Two parallel fundamental squares, with arbitrary basepoints, planes parallel to the same pair of axes, and $2s$ no more than either plane period. The transverse coordinate is the remaining one. [Reading the two reversed sides](../../Lean/FiniteLevel/LoopMarkedCoverBoxWest.lean) incurs the correct one-link shift. For cyclic distance $d_c$ and the distance $d_0$ of the corresponding positive-link bases, [the geometric computation](../../Lean/FiniteLevel/LoopMarkedCoverBoxChord.lean) gives $d_0\le d_c+2$ and $d_c\le2d_0+2$. Thus [the same clearing choice](../../Lean/FiniteLevel/LoopMarkedCoverBoxReach.lean) works with $\mu=\sigma/2$, $\kappa=2\sigma$. The [axis count](../../Lean/FiniteLevel/LoopMarkedCoverBoxCount.lean) is two per trace, and [the separation estimate](../../Lean/FiniteLevel/LoopMarkedCoverBoxAcross.lean) uses only $b_\perp$. The joint quotient is [square_response](../../Lean/FiniteLevel/LoopMarkedCoverBoxResponse.lean), with exponent $Q$ evaluated at $n=4s$ for each solo.

The selected [JointHistory](../../Lean/FiniteLevel/LoopMarkedCoverTestsHistory.lean) retains the uncut starting normalization, marked schedule data, return through the terminal cap and $\mathcal J.\mathrm{mass}/Z_0\le4$. It also contains the original panel outputs for projected multiplicity four with the chosen $d$, so the total tag budget is $16d$. Each geometric family has all three controls above with the same setup. The setup is chosen for each fixed $k$, after the admissible small chart constraint, $\ell,d$ and the late guard are fixed. The minimum depth is then fixed. For a given aspect bound, take sufficiently large admissible terminal shapes $M$. For each such $M$, the lower threshold on $\beta$ can **depend on $M$**. For each $\beta$ beyond the threshold the statement holds at every depth above the common minimum. This quantifier order allows fixed terminal size and coupling while the input mesh goes to zero. It does not give the thermal diagonal where the terminal shape and coupling increase together.
