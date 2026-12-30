# The fixed-torus continuum construction

The construction now also yields [higher log partition differences](TIME-DIFFERENCES.md) and [time derivatives of separated products](CLOVER-RESPONSE.md) in the unit normalization. These results require no large-volume hypothesis.

[Theorem](../../Lean/Observables/FixedTorusConstruction.lean) · [Limit functions](../../Lean/Observables/FixedTorusFields.lean) · [Corollaries](../../Lean/Observables/FixedTorusTests.lean) · [How to verify](../BUILD.md)

At any fixed spatial periods the [cylinder theorem](CYLINDER.md) removes the time period and proves a common gap bound for the clover products. It allows the rate to depend on the base and uses no large-area assumption.

**Moving insertions.** Under the scalar trace bound the [plane correlations are continuous](MOVING-PLANE.md) away from collisions. Volume errors are uniform on compact separated sets. One sufficiently fine lattice schedule works for every finite product as the box grows.

## Result

For every $g_2>0$, $k\in\mathbb Z$ and $R>0$, the following Lean theorem proves the original [fixed-torus target](../../Lean/Regulator/TorusLimit.lean#L185).

```lean
theorem YMCS.Torus.fixed_torus_limit {g₂ R : ℝ} (hg : 0 < g₂) (k : ℤ) (hR : 0 < R) :
    YMCS.Torus.FixedTorusLimit g₂ k R
```

The theorem uses the [regulator's signed expectation and canonical observables](../../Lean/Regulator/TorusObservables.lean#L104). With $\beta=4/(ag_2)$ and reference count $m$ satisfying $|am-R|\le a/2$, the local field is

$$
Q_{ij}(x)=a^{-3}\left(Y_{ij}(x)-\langle Y_{ij}(0)\rangle_{m^3}\right),\qquad
Y_{ij}(x)=\frac{\beta}{2}\ \mathrm{tr}(X_i(x)X_j(x)),\qquad i\le j.
$$

Here $X_i$ is the four-leaf clover normal to axis $i$. The determinant phase is retained. There are three assertions.

1. The regulated trace is real and strictly positive on every admissible finite lattice at positive inverse coupling.
2. The [reference-normalized partition function](../../Lean/Regulator/TorusLimit.lean#L37) converges to a continuous, real, strictly positive function of the three positive periods.
3. For every finite list of the six labels, the expectation of the product of the corresponding $Q$ fields has a continuous limit on separated configurations. This includes the one-point functions with reference subtraction.

The limit tests all allowed approximations to a continuum datum. The spacing tends to zero, the three side lengths tend to their prescribed positive limits, and the marked fractions of each period can approach through either side of a periodic seam. Both choices in a reference rounding tie are covered. The [definition of convergence](../../Lean/Regulator/TorusLimit.lean#L81) includes nonemptiness of the approach filter. [Uniqueness and compact uniformity](../../Lean/Observables/FixedTorusFields.lean) apply on this domain, including approximants just outside a compact set of target data. No values at coincident insertions are specified.

## Proof of the link estimate

The existing [one-step argument](LOCAL-ROWS.md) needs a representative of the linear response with a precise coefficient on the leading link term. The construction below keeps that coefficient visible throughout the axial gauge interpolation.

Let $A$ denote the response in tree coordinates, $l$ the blocking factor, and $x$ a fine site. Measure fine distances in coarse units. For a row $u$ on coarse links including their color, [`Split`](../../Lean/Observables/FluxSplit.lean) records

```math
u=c+\sum_f w_f\,\mathrm{incidence}(f),\quad
\sum_j|c_j|\le a_0,\quad
\sum_j e^{r d(x,j)}|c_j|\le b_0,\quad
\sum_f e^{r d(x,f)}|w_f|\le b_0.
```

The incidence row acts by the ordinary linear curl. The input links and faces are located at their base corners. [Addition, convex averaging and moving the anchor](../../Lean/Observables/FluxRules.lean) preserve the bookkeeping. Moving the anchor costs an exponential on $b_0$ and leaves $a_0$ unchanged.

### Start at the corners

The prediction row is a unit link minus $\tau$ times the Schur action row. [Factor the action](../../Lean/Observables/FluxExpansion.lean) into a convolution against the ordinary curl, using the [multiplier](../../Lean/Observables/FluxSymbol.lean)

$$
m_{ib}(q)=\mathrm{face}(h(C,q),k(q),b,i)\ \overline{k_b(q)} .
$$

Here $k_b(q)$ denotes the lattice difference symbol. Its zero at zero momentum gives the required zero-mode identity. The previously controlled analytic metric and reverse difference give exponential coefficient decay uniformly on the Schur orbit. At a rate $r$ no greater than half the decay exponent, [summing the coefficients](../../Lean/Observables/FluxAction.lean) costs a constant $T$ independent of the periods and $l$. Thus the action contributes only to the curl part.

The [uniform face extension](../../Lean/Observables/FluxStrip.lean) supplies a curl price $D/l^2$ for each fine plaquette. The difference between a prediction path and its straight segment is an oriented strip sum. Its transverse path has at most $6l$ steps and each strip runs for $l$ steps. Moving the anchor and averaging over prediction paths gives the [straight average at a corner](../../Lean/Observables/FluxCorners.lean) with

$$
a_0=1/l,\qquad b_0=C_0/l,\qquad
C_0=1+\tau T+6e^{7r}D.
$$

These identities are on periodic lattices themselves. Repeated sites or faces contribute with multiplicity.

### Interpolate through the three directions

In one direction the axial gauge gives convex interpolation of the two boundary values plus a [sum of curls](../../Lean/Observables/FluxError.lean). The new gauge is zero at the corners. The leading bound remains $1/l$. The [same estimate for links and outstanding straight averages](../../Lean/Observables/FluxInterp.lean) updates $C/l$ to $(e^{2r}C+2e^{3r}D)/l$. The curl is unchanged by the gauge. [Three applications](../../Lean/Observables/FluxAxes.lean) therefore give a constant independent of $l$ and a potential $P$ such that

$$
S_{x,i}=A_{x,i}+P_x-P_{x+\hat i}.
$$

[Expanding the face rows](../../Lean/Observables/FluxGauge.lean) gives an absolute weighted bound $Z/l$ on $S$. Keeping the split instead gives the required leading mass at most one on $lS$ and a finite weighted bound after moving to the parent. This proves [`uniform_links`](../../Lean/Observables/FluxLimit.lean). The [face identity with parent coefficient one](../../Lean/Observables/CellFaceBound.lean) applies in the same gauge because the added gradient has zero curl.

## Proof of the analytic estimate

Fix $l,Z,\mu$ and the [analytic center constants](../../Lean/Observables/CentreDisk.lean) $r_0,t_0,Z_0>0$. Take any representative $P,S$ meeting the bound above. Use $0<r\le\min(1,\mu,r_0)$. The absolute Taylor cost at $x$ sums the absolute values of the coefficients with weight $`\exp(r\,\mathrm{diam}(\{x\}\cup\mathrm{support}))`$. A single choice of radius must work before specifying the period counts, history, branch or representative.

Write $L$ for the quaternion chart, $E$ for the link exponential and $C=L^{-1}E$ near zero. On a small neighborhood of zero in real link angles $u$, form

```math
H_e(u)=E^{-1}\!\left[
 L(P_x u)\, L\!\left(\mathrm{fill}(\mathrm{selected}_B(C(u)))_e\right)
 L(P_{x+\hat i}u)^{-1}\right].
```

The inverse of $E$ here is the local angle chart. This construction uses quaternion gauge factors at the two endpoints. The map of three triples to the output angle is an analytic function of **nine real variables**. Each component has an absolutely convergent expansion of norm at most one at a common radius $a_*>0$ by [`turn_disk`](../../Lean/Observables/AngleProduct.lean).

* [Input](../../Lean/Observables/AngleInput.lean). Each coordinate change $C$ uses only the three colors on its own link. Its series at a sufficiently small radius $\delta$ can therefore have arbitrarily small cost uniformly in the number of links.
* [Center](../../Lean/Observables/AngleCentre.lean). Choose $0<d\le1$ with $d Z_0\le a_*$. The center series has zero constant term. Dilating it by $d$ costs at most $d Z_0$. Substitute $C(\delta u)/(t_0d)$ at cost at most one per input. The factor $d$ cancels in the evaluation. Tree edges receive the [zero series](../../Lean/Observables/AngleTriple.lean).
* [Endpoints](../../Lean/Observables/AngleWide.lean). The [tree estimate](../../Lean/Regulator/GaugeTree.lean) bounds the two endpoint rows in the weight at the first endpoint. Taking $\delta$ sufficiently small also puts both endpoint inputs inside $a_*$.

Substitution in the nine-variable series now gives, for every output coordinate, a series $W$ of cost at most one which agrees with $H_e(\delta u)$ near zero. The radius is uniform. The neighborhood of agreement may depend on the individual branch.

### Normalize only after removing degree one

The [input conversion](../../Lean/Observables/AngleInput.lean) and the output inverse chart have identity differential at zero. The [differential of the filled center](../../Lean/Observables/AngleTangent.lean) is exactly $A$. Differentiating the product at identity gives $P_x+A_e-P_{x+\hat i}=S_e$. The [ray calculation](../../Lean/Observables/AngleLinear.lean) identifies degree zero of $W$ as zero and degree one as $\delta S_e$. No common lower bound on the branch neighborhoods is needed for these identifications.

Set $\rho=t/2$. For $0<\rho\le\delta$, [form the normalized series](../../Lean/Observables/AngleShrink.lean)

$$
G(u)=S_e u+\rho^{-1} W_{\ge2}((\rho/\delta)u).
$$

It agrees with $H_e(\rho u)/\rho$ near zero. The remainder has cost at most $\rho/\delta^2$ because every term carries at least two powers of the dilation. The corner embedding is isometric, and the parent lies at distance at most three. Thus for $\rho\le\delta^2/(l e^3)$ the cost at the parent is at most

$$
e^3\left(\frac{Z}{l}+\frac{\rho}{\delta^2}\right)\le\frac{e^3 Z+1}{l}.
$$

[Orbit recovery](../../Lean/Observables/AngleOrbit.lean) proves that exponentiation gives a gauge copy of the actual center near zero. Its constant term and normalized derivative are the ones required by [`uniform_germs`](../../Lean/Observables/AngleLimit.lean). [Analytic continuation of the orbit test](../../Lean/Observables/CellOrbitGerm.lean) supplies agreement throughout the working chart.

## From one step to every mesh

[`clover_from_germs`](../../Lean/Observables/CellGermLimit.lean) combines the two results. The auxiliary variance can be set to $1$. The [choice of factors and radii](../../Lean/Observables/LocalLimit.lean) puts $l$ and $2l+1$ above the required thresholds. For dilation $b=l^i$ the [induction](LOCAL-ROWS.md) controls the link, face and face difference at orders $b^{-1},b^{-2},b^{-5/2}$. The leading constants just proved make the losses summable over the levels. The [clover comparison](PLAQUETTES.md), [signed product transport](PACKETS.md) and [two-grid argument](GRIDS.md) then give the unrestricted limit, including the reference means.

[`FixedTorusTests`](../../Lean/Observables/FixedTorusTests.lean) also proves convergence of torus-centered products and corrected contact responses at $|k|$, the scheduled $O_q(a^{32})$ clover bound for arbitrarily large $q$, the corresponding dense-list limits, and physical compactness. These follow from existing equivalences. A single contracted fermion current has a different matching problem.

## Verification and scope

The [build](../BUILD.md) includes `FixedTorusConstruction`, `FixedTorusFields` and `FixedTorusTests`. Lean 4.32.0 reports only `propext`, `Classical.choice` and `Quot.sound` for the construction. The original pinned target and regulator definitions are unchanged. The earlier paper argument explores a different gauge and is unnecessary for this proof.

This establishes separated moments at finite positive periods. The [joint infinite-volume theorem](INFINITE-CLOVERS.md) controls fixed separated products on growing boxes under a scalar trace hypothesis. The [common spectral gap](../../Lean/Observables/InfiniteCloverGap.lean) follows from the same hypothesis. Collision estimates and a surviving positive-energy signal require additional arguments.
