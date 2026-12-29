# Reflection positivity, noise dissipation and the actual predictor

[The latest criterion](SCALAR.md) uses degree proportional to the terminal coupling. It reduces the required variation price to a signed circuit estimate or a sum of conditional marginal estimates, retaining the separate history and finite-size hypotheses.

The [two-copy test](CANCELLATION.md) concerns a projected signed law. The following two estimates hold **without chart assumptions**. At the microscopic end, the test holds with constant one on the straight observations. At every later step, the excess over one is controlled by the energy dissipated in that single noise step, with a price independent of the starting depth. [Charts.replacements](../../Lean/Clover/TwinCriterion.lean) uses both estimates. The remaining comparison concerns the deterministic change of paths.

## Quantities on the physical history

Take a terminal shape $M$ with even sides of at least four sites, terminal coupling $\beta>0$, integral level $k$, dilation $\ell$, depth $n$ and any nonnegative integer degree $m$. At distance $j$ back from the terminal mesh write $M_j$ for the refinement by $\ell^j$ and $\beta_j=\ell^j\beta$. Let $F_j$ denote the [actual unrestricted law](../../Lean/Clover/TwinStages.lean) at $M_j$ after the first $n-j$ pushes. Its complex trace $Z$ is exactly the same for every $j$. All Haar probabilities below are normalized.

For a measurable map $T$ to terminal fields, put
$$
   c(T,F)_b=\int a_b(TU)F(U)\,dU,\qquad
   C(T,F)=\sum_b |c(T,F)_b|^2.
$$
Here $a$ is the unit tensor from [the polynomial kernel](../../Lean/Clover/ReplicaTensor.lean). [The double integral identity](../../Lean/Clover/TwinSignal.lean) applies to $C$ with any such projection. Let $T_j$ be the $j$ straight contractions to $M$. Let $P$ be the actual [normalized path predictor](../../Lean/Regulator/CompactMean.lean) for the step from $M_{j+1}$ to $M_j$, with the stipulated fallback. Define

$$
 B_j=C(T_j,F_j),\qquad A_j=C(T_j\circ P,F_{j+1}),\qquad g_j=A_j-B_{j+1}.
$$

Thus $B_0$ is the desired pairing. Each [increment](../../Lean/Clover/TwinGain.lean) compares two deterministic readings of **the same signed input**. The second reading uses straight segments for that step. No variation has replaced the phase.

## Sharp bound at the microscopic end

For the observable $T_n$, any continuous real function $D(x,y)$ of two links with $|D|\le1$ and $D(x^{-1},y^{-1})=D(x,y)$, and any subset of terminal links, [the marked two-copy integral](../../Lean/Clover/TwinObserve.lean) satisfies
$$
 \left|\int dU\,dV\, F_n(U)\overline{F_n(V)}
     \prod_{e\ \mathrm{marked}}D((T_nU)_e,(T_nV)_e)\right| \le |Z|^2 .
$$
In particular $B_n\le |Z|^2$. The conclusion includes $n=0$, all integer levels, and every degree, with no cost growing with the number of links.

The [product Gram representation](../../Lean/Clover/TwinGram.lean) combines the determinant and its conjugate at fixed boundary fields. The two-copy Haar integral admits simultaneous reflection in both factors. Each marked link lying on the shared wall costs at most one. [Reflection](../../Lean/Clover/TwinScore.lean) bounds twice the original modulus by the sum of the two copied moduli after erasing the wall marks. Choose a maximizing configuration with the fewest marks. If there is a mark, a cut puts it on the wall and at least one copied maximum has fewer marks, a contradiction.

The argument passes through any continuous map that [commutes with pasting the halves](../../Lean/Clover/TwinScreen.lean) for a suitable fine cut above every observed cut. The [geometry of straight segments](../../Lean/Clover/TwinPreserve.lean) verifies this, including the normal reversal and the periodic boundary. No such property of $P$ is used.

## What the actual noise pays

For **every** $j<n$,
$$
  0\le B_j\le A_j,\qquad B_j-|Z|^2\le C_r (A_j-B_j),\qquad
  C_r=r^2\exp\left(\frac{\beta E\pi^2}{r^2}\right),\quad r=1,2,\ldots ,
  \tag{1}
$$
where $E$ is the number of terminal links. [The proof](../../Lean/Clover/TwinSaving.lean) has no dependence on $m,n,j$ in the price. Taking $r=\lceil\sqrt{\beta E\pi^2+1}\rceil$ gives $C_r\le 2e(\beta E\pi^2+2)$ by [rounding](../../Lean/Clover/TwinPolyCost.lean). The first inequality alone implies
$B_0\le |Z|^2+\sum_{j<n}g_j$ by [telescoping](../../Lean/Clover/TwinTotal.lean).

1. **Move the noise.** Write $s=\beta_j$ and let $p_s(Z')$ be the product link density proportional to $\exp(-s\sum_e d(Z'_e))$, $d(x)=1-\Re\operatorname{tr}(x)/2$. For a fixed pre-noise field $U$ and a terminal rotation $H$, the [prefix frame construction](../../Lean/Clover/TwinCovariance.lean) gives $K$ such that
   $T_j(KZ'K^{-1}U)=HT_j(Z')H^{-1}T_j(U)$ for all $Z'$. Haar measure and $p_s$ are invariant under these conjugations. The identity is applied inside a single conditional integral, so a measurable selection of $K$ is unnecessary. The [noise average](../../Lean/Clover/TwinOrbits.lean) gives the translated response $v(G)=c(GT_j,F_j)$ as the average of $f_G(Z')=c(GT_j(Z')T_jP,F_{j+1})$. Its squared norm is $B_j$. Each integrand has squared norm $A_j$ by [common left invariance](../../Lean/Clover/TwinRotate.lean). The summed variance is therefore $A_j-B_j$.
2. **Compare a shift.** For $q(Z')=p_s(Z'U^{-1})$, [the centered difference](../../Lean/Clover/TwinSecond.lean) on $SU(2)$ gives
   $q(Z')^2\le \exp(2s\sum_e d(U_e))p_s(Z')p_s(Z'U^{-2})$.
   Applying [weighted Cauchy–Schwarz](../../Lean/Clover/TwinCauchy.lean) to the centered coefficients and the frame identity with $H=T_j(U)$ gives
   $$
     \|v(G T_j(U))-v(G)\|^2\le
       \exp(2s\textstyle\sum_e d(U_e)) (A_j-B_j).
   $$
   This [variance comparison](../../Lean/Clover/TwinDissipate.lean) uses the true product noise, with no lower bound on its global minimum.
3. **Divide the rotation.** Given a terminal field $Y$, take a root of order $r\ell^j$ on each link. [The circle construction](../../Lean/Clover/TwinPolar.lean) bounds its defect by $\pi^2/(2r^2\ell^{2j})$, also at $-1$. [Spread the roots](../../Lean/Clover/TwinDistribute.lean) along the $\ell^j$ links of each disjoint segment and put identity elsewhere. This gives a field $U$ with $T_j(U)^r=Y$. [The price](../../Lean/Clover/TwinLift.lean) satisfies $2s\sum_e d(U_e)\le \beta E\pi^2/r^2$. Summing $r$ displacements costs $r^2$ in squared norm.
4. **Average over the terminal group.** The orbit mean is [the mean tensor times the trace](../../Lean/Clover/TwinHaarMean.lean), whose norm is at most $|Z|$. The mean minimizes squared distance. The preceding estimate for every $Y$ therefore bounds $B_j-|Z|^2$ by the right side of (1) via [the Poincaré inequality](../../Lean/Clover/TwinPoincare.lean). This is a statement about response vectors under the noise. It does not assume a probability interpretation of $F_j$.

## The missing estimate

Set $S=\sigma\beta$ and $m=\lceil\beta^{10}\rceil$. On the actual grids at sufficiently large $k$, [the price bound](../../Lean/Clover/TwinEligible.lean) gives $S\ge1024$ and an $r$ with $C_r\le e^{S/32}$. At any $j<n$ maximizing $B_i$ over $0\le i\le n$, one has $A_j-B_j\le g_j$. If the maximum occurs at $n$, the microscopic bound suffices. Two alternatives for [each required shape](../../Lean/Clover/TwinAfter.lean) are thus

* $g_j\le e^{3S/16}|Z|^2$ at every maximizing $j<n$, or
* $\sum_{j<n}g_j\le(e^{S/4}-1)|Z|^2$ with the actual signs.

The [maximum argument](../../Lean/Clover/TwinMaximum.lean) and [slack estimate](../../Lean/Clover/TwinAlternatives.lean) recover $B_0\le e^{S/4}|Z|^2$. The first alternative tolerates a depth-independent cost per scale, even if it is positive and not summable. A proof for the normalized predictor is still needed. Neither alternative follows from changing the two inputs separately to absolute values. The remaining hypotheses in [the construction theorem](../../Lean/Clover/TwinCriterion.lean) include the tracked histories, later rows, last correction and the two accurate [finite-size readings](PRECISION.md) on common arbitrarily fine meshes. The physical gap also requires visibility.
