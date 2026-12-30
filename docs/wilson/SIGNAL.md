# A nonzero Wilson response at fixed physical momentum

At each fixed nonnegative integer level, a sufficiently small cubic torus supports a square Wilson observable whose centered Fourier response is strictly larger at an interior time than at the midpoint. Both the square and the interior time interval retain positive physical size as the mesh tends to zero. The detected spatial frequency has an odd first component.

## Observable and scope

Use the uncut signed expectations and the cubic construction of [WILSON.md](WILSON.md). Write $W_X$ for one half of the fundamental trace around an oriented coordinate square based at the site $X$ in a spatial slice. Normalize by its own expectation on the same finite lattice. For fine side $N$, integer lag $u$ and spatial displacement $v\in G_N=(\mathbb Z/N)^2$ set

```math
 K_N(u,v)=\frac{\langle W_{(v,u)}W_{(0,0)}\rangle}
                  {\langle W_{(v,u)}\rangle\langle W_{(0,0)}\rangle}-1,
 \qquad
 C_{N,m}(u)=\frac1{|G_N|}\sum_{v\in G_N}e^{2\pi i m\cdot v/N}K_N(u,v).
```

The means are nonzero on the late range used here. No positive lower bound on their bare continuum limits is assumed. The factor $1/|G_N|$ is normalized spatial Haar measure. Equivalently use the weight $e^{2\pi i m\cdot x/N}/|G_N|$ in the first slot of $K_N(u,x-y)$ and its complex conjugate in the second. In the code, the stored two-window response has a constant $1$ added back to every centered pairing, even for a zero-average wave. Thus [curve](../../Lean/Signal/WModeLimits.lean) subtracts $1$ from that stored response.

For every [torus limit](../../Lean/Wilson/WilsonSpaceTorusPeriod.lean) on the selected schedule which contains the chosen side as a probe, denote the resulting curve by $C_m(t)$, $0<t<1$. The limit uses arbitrary integer dates with $u/N\to t$. Both $t$ and spatial coordinates are fractions of the period $z$. There are a finite set $S\subset\mathbb Z^2$, a window $0<\delta^2<\delta<1/2$ and a number $\gamma>0$, fixed before choosing the continuum subsequence, such that some $m\in S$ and $t\in[\delta^2,\delta]$ satisfy

```math
  m_1\text{ odd},\qquad C_m(t)-C_m(1/2)\ge\gamma .
```

The curve is continuous, real and nonnegative on the open time interval. The physical momentum $2\pi m/z$ is fixed under refinement. The result allows $m$ to depend on the limit, and $S,\gamma,\delta$ to depend on the level, period and side. It gives no specified low mode, infinite-volume mass gap, continuum uniqueness or uniformity in the level.

[The directed energy estimate](SIGNAL-ENERGY.md) gives a common early time interval and a lower bound on the spectral weight of the selected mode. [The sharp-pair theorem](VISIBILITY.md) transfers that bound to the original spatial position and treats both signs of the level.

## Order of choices

Take any sufficiently large odd dilation $\ell\ge32$ and fix $k\in\mathbb N$. Take any sufficiently large positive integer $h$ for the [period theorem](../../Lean/Wilson/WilsonPeriod.lean) and the continuum construction. Put $M=10h$, the terminal side in sites. The exponent for the continuum contact estimate $\theta_{\rm pub}\in(0,1)$ may be fixed after $h$. For depth $n$ take

```math
 N=M\ell^n,\qquad F=M/z,\qquad \beta_0=N/z,\qquad a=\lfloor\alpha N\rfloor.
```

Here $F$ is the terminal coupling and $\beta_0$ the fine coupling. The physical side tends to $\alpha z$ in units of $4/g_3^2$. The probe parameter in the existing construction is $10\alpha$.

1. Fix $p=9M^3+1$. Constants may depend on the setup and $M$.
2. Choose $\rho>0$ sufficiently small. Define $A=\rho/(4096p^2)$, a lower bound on a weighted Schur covariance.
3. Choose any sufficiently small $\alpha>0$ with $3p\alpha<1$, $8\alpha\le1$ and $10\alpha$ in the admissible probe range. The precise smallness required for the errors is given below.
4. Use local comparison exponent $\theta=cM\alpha/(4\rho)$, where $c>0$ is the fixed rate in the first rejection estimate. This exponent only needs to be positive. It leaves the earlier choice of $h$ unchanged.
5. For every sufficiently small fixed $z>0$, put $\delta=\exp(-\rho/(\alpha z))$. Only now take $n\to\infty$. The estimates below can require very large depths, including $\delta^2 N\ge1$.

## Expansion of a signed two-square ratio

The [common history](../../Lean/Signal/WSignedSchedule.lean) for a fixed $n$ and $z$ comes from the period theorem at tolerance $\alpha$ and auxiliary exponent $1/2$. Intersect its late range with [the separate condition](../../Lean/Wilson/WilsonThreshold.lean) at the local exponent $\theta$. The latter condition applies to every history at those parameters. Thus one plan $\pi$, including its coordinate choices, serves all pairs. The exponent $\theta_{\rm pub}$ supplies the integrable majorant for the continuum construction. This separate construction may use a different internal plan because the estimates meet on the same uncut lattice law. The single-mean estimate on this history gives

```math
 \left|e^{\lambda_X}\langle W_X\rangle-1\right|\le\varepsilon,\qquad
 \varepsilon=\alpha+x_*(10\alpha)^2\le 1/2 ,
```

where $`x_*>0`$ is the fixed area constant. The scalar $\lambda_X$ removes the within-trace contractions. The same mean occurs in the final uncut ratio.

For translates $X,Y$ let $u$ be their cyclic time distance in fine steps. Let $R_r$ be the ordered Gram matrix of the $8a$ signed link slots on the two traces at layer $r$, indexed as in [Chain](../../Lean/FiniteLevel/LoopMarkedPairSumChain.lean). Two occurrences on the same physical link remain separate slots. Set

```math
 A_{ij}=\sum_{r=1}^n R_r(i,4a+j),\qquad Q_{XY}=\sum_{i,j=1}^{4a} A_{ij}.
```

All entries are real. Translation invariance of the uncut law is available. The proof does not require translation invariance of $Q$.

The [rate identity](../../Lean/FiniteLevel/LoopMarkedCoverMatchSplit.lean) gives exactly $\lambda_X+\lambda_Y$ for the within-trace scalar. The expansion assigns a path interval to each same-trace contraction and leaves the cross pairs separate. By the [distance estimate](../../Lean/FiniteLevel/LoopMarkedLagZone.lean) and its [logarithmic bound](../../Lean/Signal/WSignedCap.lean), for $R(u)=N/(u+1)$,

```math
 H_0=\sum_{r,i,j\ {\rm across}}|R_r(i,j)|
 \ \le\ K_*\alpha z(1+\log R(u)),\qquad |Q_{XY}|\le H_0/2 .
 \tag{1}
```

Both orders enter $H_0$. The setup constant $`K_*>0`$ is fixed before $\rho$. This estimate includes $u=0$. A second lower bound $u'$ on the distance between *every* pair of cross-slot origins can be used in (1), even when it comes from an in-plane coordinate. The signed first rejection estimate continues to use temporal separation.

Here is the analytic remainder in the [conditional formula](../../Lean/Signal/WSignalGeometry.lean). Let $`L_0=C_*/\beta_0`$ be the per-layer absolute row bound. Let $`T=3\,\mathrm{unitBound}=O_M(1/F)`$ be the weighted row estimate for the intervals. Write $`d_*`$ for the positive integer in the copied-slot encoding and $`c_*=\tfrac32\,\mathrm{copies}(d_*)^2`$. Use a common upper bound $H_*$ for the geometric estimate of $H_0$. Put

```math
 H=c_*H_*,\quad D=13\cdot8a\cdot(c_*T)(3c_*L_0),\quad B_0=2c_*T.
```

The remaining exponential cost on the entire accepted angular chart of radius $b\le1$ is

```math
 A_0=8a\,b\,\mathrm{copies}(d_*)\,W\,\ell^{1-n}
     +32a d_*[\mathrm{totalBill}+\mathrm{fixed}]
 \ \le C_M(\alpha+\alpha z)
```

for $n\ge1$, with fixed slot budget $W$ and sufficiently small $z$. The bounds used here are $\mathrm{totalBill}=O_M(1/(\beta_0 F))$ and $\mathrm{fixed}=O_M(1/\beta_0)$.

If $H\le1$, after removing the constant and the second-order term from the tilted conditional two-trace ratio, the norm is bounded by

```math
 e^D\!\left[e^H(e^{A_0}-1)+H^3\right]+3(D+4B_0)e^D.
 \tag{2}
```

One first truncates the cross-pair exponential at degree two. Every monomial of order $j$ involves at most $2j$ additional slots. [Clearing the other activities](../../Lean/Signal/WSignalCost.lean) therefore costs at most $(D+2jB_0)e^D$ on the first three powers when the cross norm is at most one. The cubic tail contributes the displayed $H^3$ term. The estimate stays uniform in the fine side after the within-trace scalar has been removed.

A single generator has zero trace. In the second coefficient two cross pairs must occupy different slots on both traces. Two generator insertions of colors $s,t$ on a given trace give $-\delta_{st}$ after normalization, in either order. Combining the two orders of each cross pair cancels its factor $1/2$. The exponential then supplies $1/2$. Thus [the exact coefficient](../../Lean/Signal/WSignalOrdered.lean) is

```math
 \frac32\sum_{\substack{i\ne k\\ j\ne r}} A_{ij}A_{kr}.
```

By [the row and column bounds](../../Lean/Signal/WSignalMass.lean), inserting the deleted terms changes the result by at most $\tfrac32 H_0 nL_0$. Write $E_{\rm ang}$ for (2) plus $\tfrac32 H_* nL_0$. The [square comparison](../../Lean/Signal/WSignalSquare.lean) to $1+\tfrac32 Q_{XY}^2$ holds at **every** accepted terminal angular point. The conditional denominator is nonzero there.

### Return to the uncut law

[Gauge covariance](../../Lean/Signal/WSignedOrbit.lean) transports the difference estimate to the tube of accepted terminal configurations. Integrate the difference against the terminal total variation, whose ratio to the original partition function is at most four. Multiply the main term by the **signed** unmarked tube integral, preserving cancellation. The normalized unmarked integral differs from one by at most $E_{\rm exit}=Ue^{-cF}$, where $U,c>0$ are fixed before choosing $\theta$. The [two-trace rejection bound](../../Lean/Signal/WSignedOffset.lean) costs $e^\theta R(u)^\theta E_{\rm exit}$, with arbitrary spatial displacement. For $u\ge\delta^2 N$,

```math
 e^\theta R(u)^\theta E_{\rm exit}\le
 U e^\theta\exp\!\left(-\frac{cM-2\theta\rho/\alpha}{z}\right)
 = U e^\theta e^{-cM/(2z)} .
```

The factor $e^\theta$ is fixed before $z$ varies. The estimate uses no positivity of a conditional signed density.

Write $K(X,Y)$ for the uncut centered ratio at the given ordered pair. The two tilted single means have modulus at least $1/2$. For $H_*\le1$ the main term has modulus at most three. [Division by the single means](../../Lean/Signal/WSignedRatio.lean) cancels all tilts and gives

```math
 \left|K(X,Y)-\tfrac32 Q_{XY}^2\right|
 \le16E_{\rm ang}+4(e^\theta R(u)^\theta+3)E_{\rm exit}+36\varepsilon .
 \tag{3}
```

### Choosing the tolerances

Use $`H_*=3K_*\rho`$ throughout the band $u\ge\delta^2N$. This dominates (1) once $\alpha z\le\rho$. By [the exact scaling identity](../../Lean/Signal/WSignedScaled.lean) and [the nested limit](../../Lean/Signal/WSignedLimit.lean), the angular upper bound tends to

```math
 E_* = e^{c_*H_*}\big(\exp(8M\alpha\, b\,\mathrm{copies}(d_*)\, W\ell)-1\big)
        +(c_*H_*)^3 .
```

Here convergence means that for every positive tolerance, for all sufficiently small fixed $z$, every sufficiently large $n$ works. In particular $nL_0\to0$ at fixed $z$, and the angular term in $`E_*`$ need not vanish at fixed $\alpha$.

[Choose](../../Lean/Signal/WSignedStrength.lean) $\rho$ so $`A,H_*,c_*H_*\le1`$ and $`16(c_*H_*)^3<A^2/400`$. This is possible because the left side is cubic in $\rho$ and the right side is quadratic, with $p$ already fixed. Taking $\alpha$ sufficiently small gives $\varepsilon\le1/2$ and $`16 E_*+36\varepsilon<A^2/400`$. Finally [the common late estimate](../../Lean/Signal/WSignedPayable.lean) makes (3) at most $A^2/200$. The same choice of $z$ gives $128B<A$ and $B(1+\log 8)\le A/100$ with $B=K_*\alpha z$.

If $N\le8(u+1)$, (1) gives $|Q_{XY}|\le A/100$. The same bound holds if the cyclic first-coordinate distance between the two bases is at least $\lfloor N/8\rfloor+a$. Indeed each origin is displaced from its base by a number in $[0,a]$ along that axis, so the [remaining distance](../../Lean/Signal/WSignedLateral.lean) is at least $\lfloor N/8\rfloor$. Applying (3) at the original temporal lag and using only this improved estimate for $Q$ gives

```math
 |K(X,Y)|\le A^2/100 .
 \tag{4}
```

Both comparisons require $u\ge\delta^2N$. They are combined with the all-lag bound on $Q$ in [CommonHistory.four](../../Lean/Signal/WSignedFour.lean).

## A lower bound from one color of the Schur covariance

We use trial fields on the *fine* torus. The key point is to subtract only a finite-dimensional terminal contribution.

Write $X_m$ for real fields with three colors on each positive bond of the grid at depth $m$, and $q_m$ for their real Schur metric. The starting form is $q_0(x,x)=\beta_0\sum_{c,e<f,y}|(dx^c)_{ef}(y)|^2$. A current $L_C$ on $X_0$ adds the signed color-zero components along the oriented contour $C$. A square current is neutral, meaning it is equal on any two fields with equal $q_0$ pairing against all tests. Indeed the difference of the fields has zero $q_0$ energy, hence zero curl, and telescoping the square expresses its circulation as the sum of its curls.

For finitely many placements $C_v$ of equal length and any real coefficients $a_v$, write $L=\sum_v a_v L_{C_v}$ and $\mathcal V=\sum_{v,w}a_v a_w Q_{C_v C_w}$. For **each** fine test $x$ choose a terminal field $y(x)$ before choosing the coefficients or the placements. With $\Lambda$ the composite of the pure low lifts, the [trial inequality](../../Lean/Signal/WSignalMaster.lean) is

```math
 \mathcal V\ge0,\qquad
 |L(x)-L(\Lambda y(x))|^2
 \le [q_0(x,x)-q_n(y(x),y(x))]\mathcal V .
 \tag{5}
```

Four identities justify (5).

* The recursive $\mathrm{Inputs.Stage}$ on the recorded channel fixes the covariance uniquely with the given depth, dilation and grid. Its solved action is used at that step. The actual accepted branch agrees with that action and its center as germs by $\mathrm{Move.data}$. In [WSignalLink](../../Lean/Signal/WSignalLink.lean), the centered high Hessian has the same positive operator by germ transfer. Since $\beta_{\rm in}\epsilon^2=\ell$ with $\epsilon>0$, the exact high displacement derivative is the Schur high lift. There is no further coupling factor. The low lift is the derivative of the solved center. [WSignalTraceback](../../Lean/Signal/WSignalTraceback.lean) gives for every incoming field $x_m$ a coarse $x_{m+1}$ and a real white vector $u_m$ with

```math
 x_m\sim B_m x_{m+1}+D_m u_m,\qquad
 q_m(x_m,x_m)=q_{m+1}(x_{m+1},x_{m+1})+\|u_m\|^2.
```

  Here $\sim$ denotes equality of pairings in the relevant metric, $B_m$ the low lift and $D_m$ the whitened high lift. Existence of the normalized forms uses only the available center at angle zero. The maps $B_m$ preserve equivalence, by the matched Schur equations.
* The physical low return in the observable is a rotated accepted center. The coordinate maps have the same tangent at the unit link, including the inverse factor $2/t$ in the decoder. The extra derivative of the rotation has the form $a(y)-a(y+e)$ for each component. Its curl vanishes. [WSignalThrough](../../Lean/Signal/WSignalThrough.lean) proves inductively along **arbitrary** incoming differentiable curves that the resulting fine derivative agrees modulo the fine kernel with the composition of the $B_m$. This matters for a high displacement followed by many low returns. The equality is only used after summing the neutral current.
* The slot jet of the actual displacement and returns is $\epsilon P_j$, where $P_j$ is the fitted model row. In color zero its representing real vector has entries $\epsilon(P_j(\mathrm{pulse}_{r,c}))_0$. The inner product of two such representatives equals the actual $`\epsilon^2\,\mathrm{pairing}(P_i,P_j)`$ by color covariance. This is [WSignalWhite](../../Lean/Signal/WSignalWhite.lean). Reverse bonds carry the derivative of the inverse. Differentiating the untraced slots and **then** pairing their color-zero components produces the circulation. The normalized trace itself has zero first derivative.
* One must also justify using one white vector space for all pairs of translates. The [finite assembly](../../Lean/Signal/WSignalEnsemble.lean) uses a one-slot multilinear rule identically zero. Its marked function is admissible, its multiplicity is at most one, and hence the slot data are available. Stack the resulting rows on the common plan, using uniqueness of each whitening. A finite auxiliary row budget suffices, since the slot identities hold before a price is attached, and the row price grows linearly with strictly positive coefficient. This auxiliary budget is never inserted into (1) or (2). The [common row theorem](../../Lean/FiniteLevel/LoopMarkedCoverMatchRows.lean) identifies each rectangular block with the independently priced two-trace chain including all coincidences. [WSignalCoherent](../../Lean/Signal/WSignalCoherent.lean) sums them with all the weights. Consequently $\mathcal V$ is the sum of the squared norms of the weighted high representatives. Telescoping the source and applying real Cauchy–Schwarz across the levels gives (5).

Choose $p=9M^3+1$ trials $x_r$ and windows $L_j$ with common responses $`L_j(x_r)=S\,1_{j=r}`$ and $q_0(x_r,x_r)\le Q_0$. Since the terminal fields have real dimension $9M^3$, choose a dependence $\sum_r b_r y(x_r)=0$, scaled so that $b_j=1$ for some $j$ and $|b_r|\le1$ for every $r$. For this $j$,

```math
 |S|=\left|\sum_r b_r[L_j(x_r)-L_j(\Lambda y(x_r))]\right|
 \le p \sqrt{Q_0\mathcal V_j}.
 \tag{6}
```

This is [WSignalFamily.demonstrate](../../Lean/Signal/WSignalFamily.lean). It allows the surviving window to vary with the lattice depth and does not require an upper bound on any inverse terminal operator. The factor $p^2$ after squaring is fixed before the error tolerances are chosen.

## Explicit logarithmic trials

Put $d=\lfloor\delta N/4\rfloor$, $w=d+1$ and $J=\lfloor\rho/(2\alpha z)\rfloor$. Require

```math
 a\ge\alpha N/2,\quad 3pa<N,\quad 8a\le N,\quad J\ge\rho/(4\alpha z),\quad
 w\,2^J\le a .
 \tag{7}
```

These follow in the indicated order of choices. In fact $4\alpha z\le\rho$ gives the lower bound for $J$. We have $2^J\le\delta^{-1/2}$, $\sqrt\delta\le\alpha/2$ for sufficiently small $z$, and $w\le\delta N$ when $\delta<1/2$ and $\delta^2N\ge1$. See [the discrete fit](../../Lean/Signal/WSignalFit.lean) and [the lattice rounding estimates](../../Lean/Signal/WSignedLayout.lean).

Use coordinates $(x,y,t)$ represented in $`\{0,\ldots,N-1\}`$. For trial number $r=0,\ldots,p-1$ take the field with all entries zero except color zero on the positive horizontal bonds, where it is

```math
 f_r(x,y,t)=1_{[3ar,3ar+2a)}(x)\sum_{h=0}^{J-1} b_{w2^h}(y)b_{w2^h}(t),
 \qquad
 b_R(j)=\frac{\min(R,(2R-|j-a|)_+)}{R}.
```

Each window $j$ uses squares based at

```math
 (3aj+v_1,\ a+v_2,\ a+s),\qquad
 0\le v_1,v_2,s\le d ,
```

with any common probability weights. Their positive horizontal side samples the plateau $J$ for $j=r$ and zero otherwise. The other horizontal side has $y\ge2a$ and contributes zero. By (7) no tested side wraps around the torus. This gives [the diagonal reading](../../Lean/Signal/WSignalOrthogonal.lean) $S=aJ$.

Only transverse derivatives contribute to the curl energy. In each one-dimensional factor the jump is at most $1/R$ in modulus and the support of either values or jumps has size at most $4R+1$. The cyclic edge at $N-1$ has zero jump, since $2R\le a$ and $4a<N$. If the $R$ jump is nonzero both endpoints have distance at most $2R$ from $a$, so any larger dyadic radius has equal values there. Squaring a derivative of the sum therefore has **no cross terms**. For one radius the sum of squared values in one variable is at most $5R$, and of squared jumps at most $5/R$. The contribution to the two-dimensional energy is at most $2(5R)(5/R)=50$. There are $2a$ horizontal positions. Applying [the energy bound](../../Lean/Signal/WSignalWork.lean) in (6) gives

```math
 Q_0=100\beta_0 aJ,\qquad
 \max_j \mathcal V_j\ge\frac{aJ}{100\beta_0 p^2}
 \ge \frac{\rho}{800 p^2} \ge A,\qquad
 A=\frac{\rho}{4096p^2}.
 \tag{8}
```

The finite assertion [Signal.guarantee](../../Lean/Signal/WSignalGuarantee.lean) takes the common plan, supplies the required matrix blocks and selects a translate. The trial field can have arbitrarily large amplitude. It is only used in a linear tangent-space inequality.

## Forcing a signal away from contact

Choose a continuous bump $f$ on the unit spatial torus with $0\le f\le1$, positive Haar integral $m_f$ and nonzero values confined to $(0,\delta/4)^2$. [Signal.window](../../Lean/Signal/WSignalBump.lean) constructs it from the product of two open arcs around $\delta/8$. This gives the required support simultaneously on every sampled grid. Write

```math
 m_N=|G_N|^{-1}\sum_x f(x/N),\qquad p_x=\frac{f(x/N)}{|G_N|m_N}.
```

Since $m_N\to m_f>0$, the probabilities are defined on a tail. Take dates $0,\ldots,d$ uniformly and independently of $x$. In (8) use exactly these product weights. [Signal.mean](../../Lean/Signal/WSignalMean.lean) and [CommonHistory.verified](../../Lean/Signal/WSignedInput.lean) give a **single** real kernel $Q$ on pairs of sites and a common origin $o$ for which the mean of

```math
 Q_{ij}(x,y)=Q_{o+(x,i),\,o+(y,j)}
```

over two independent draws is at least $A$. This is the same $Q$ as in (1) and (3). The origin may change with $n$.

The contribution of $|i-j|<\delta^2N$ to this mean is at most $64B$. Indeed (1) is bounded above using $1+\log R\le2\sqrt R$ for $R\ge1$. For one date, each distance occurs at most twice. With $b'=\lfloor\delta^2N\rfloor+1\le2\delta^2N$,

```math
 \sum_{s=0}^{b'-1}2\sqrt{N/(s+1)}
 \le4\sqrt{Nb'}\le8\delta N .
```

Divide twice this by $d+1\ge\delta N/4$. These are [the finite sums](../../Lean/Signal/WModeTiny.lean), including $i=j$. Since $128B<A$, [some dates](../../Lean/Signal/WModeChoose.lean) satisfy

```math
 \delta^2 N\le |i-j|\le\delta N,\qquad \sum_{x,y}p_xp_y Q_{ij}(x,y)\ge A/2 .
```

No sign assumption on individual entries of $Q$ is needed.

Put $u=i-j$, $r=(N/2,0)$ and $D_u(v)=K_N(u,v)-K_N(N/2,v)$. The grid side is even. The translations by $o$ disappear in the uncut ratio by [exact translation and normalization](../../Lean/Signal/WSignalPositions.lean). The cyclic date separation is exactly $|i-j|$, including either sign. On the support of the bump, $x_1,y_1\le\lfloor N/8\rfloor$. The displacement $x-y+r$ has first-coordinate distance from zero at least $\lfloor N/8\rfloor+a$ by [the antipodal estimate](../../Lean/Signal/WSignalAntipode.lean). Apply (3) to $K_N(u,x-y)$ and (4) to the other three terms. [Signal.assembleTrial](../../Lean/Signal/WSignalTrial.lean) implements the signs and coordinates for this step. Hence

```math
 \Re\big(D_u(x-y)-D_u(x-y+r)\big)
 \ge \tfrac32 Q_{ij}(x,y)^2-4A^2/100 .
```

Averaging $Q^2\ge A Q-A^2/4$ gives a lower bound of $A^2/4$ for the last display.

For a spatial test $g$ put

```math
 C_{N,g}(u)=|G_N|^{-2}\sum_{x,y}g(x/N)\overline{g(y/N)}\,K_N(u,x-y).
```

Take $g(x)=f(x)-f(x+(1/2,0))$. Since $2r=0$ on the grid, expanding the pairing gives [twice the contrast](../../Lean/Signal/WModeDouble.lean), with factor $m_N^2$ for the unnormalized weights. Reversing $u$ exchanges $x,y$, so the response of this real test is unchanged. [Trial.witness](../../Lean/Signal/WModeTrial.lean) gives

```math
 \Re\big(C_{N,g}(|u|)-C_{N,g}(N/2)\big)\ge
 \tfrac12 A^2m_N^2\ge\tfrac18 A^2m_f^2>0
 \tag{9}
```

on a tail. The second inequality uses convergence of the sampled mass. In particular (9) involves genuine fixed spatial smoothing and a compact interval of separated lags. The spatial mass factor is essential and can be very small.

## From a real bump to a fixed Fourier character

The [finite comparison at all late depths](../../Lean/Signal/WSignedSchedule.lean) uses the same setup for the single-mean estimate, the trial energy and the four uncut comparisons. [WindowSetup.test_boxes](../../Lean/Signal/WSignedSides.lean) orders the choices of $h,\rho,\alpha,z$. At each fixed $z$ it gives a single bump and constants working eventually when the sampled mass is positive. [Mass convergence](../../Lean/Wilson/WilsonSpaceTailMass.lean) gives this last property along every spatially refining subsequence. The needed continuum assumptions in [Momentum.visible](../../Lean/Signal/WModeVisible.lean) are spatial refinement and a common torus limit for the same uncut ratios, with eventual even boxes, fine parameter $\beta_0\ge1$, nonzero means, contact control and continuous test limits. These hold on the common physical schedule. The intersection of the two ranges uses the original uncut ratios and leaves $h$ fixed when the local exponent is recomputed.

On the band in (9), the [mixed reflection estimate](../../Lean/Signal/WModeGrid.lean) bounds $K_N$ uniformly over spatial offsets at both dates. Approximate $f$ uniformly by a trigonometric polynomial **in the first slot only**. Taking its half-period difference removes every even first frequency. Since the second test has normalized $\ell^1$ norm at most one, the error is at most twice the approximation error times the uniform bound on $D_u$. Choose it to be less than half the right side of (9). Each remaining character reads only its own coefficient of $D_u$, multiplied by a second-slot factor of modulus at most one. This [finite list](../../Lean/Signal/WModeFinite.lean) depends on the physical test and the interior estimates, independently of $N$. At least one mode has a change bounded away from zero in modulus.

For every fixed mode, reflection positivity at **both time parities** gives a real nonnegative $C_{N,m}$ on interior dates. The $2$ by $2$ [Hankel inequality](../../Lean/Signal/WModeHankel.lean) and time reversal give

```math
 2C_{N,m}(N/2)\le C_{N,m}(|u|)+C_{N,-m}(|u|),
 \qquad C_{N,m}(N/2)=C_{N,-m}(N/2).
```

A negative change at $m$ therefore gives at least as large a positive change at $-m$. This argument requires no individual time monotonicity of a complex test. Adjoin the negatives to the finite list. Some fixed odd mode then has a uniformly positive increase along a further subsequence, and $|u|/N$ converges along a further extraction to $t\in[\delta^2,\delta]$. [The detector](../../Lean/Signal/WModeDetect.lean) uses convergence at moving dates in the original torus limit, so the conclusion holds for that same limit. No assertion about contact values or a prior Fourier cutoff enters the proof.
