# Sharp Wilson pairs in spatial mean square

**Scope of verification.** The [Fourier series at each fixed interior time](../../Lean/Signal/WSignedSeries.lean) and the [diagonal loss criterion](DECOMPOSITION.md) are now formalized. The small-box formula, the spatial mean-square test and their consequences below are paper deductions pending review. Work on the [joint small-torus subsequence](../../Lean/Wilson/WilsonSpaceLossPeriod.lean), with any of its countably many side labels. The input is the original uncut pair divided by the two single expectations and centered by subtracting $1$. No further lattice estimate is assumed. We give an exact test for sharp loss, a strictly weaker test for spatial mean-square convergence and a decomposition of its possible error.

## 1. Coefficients and a box test

For $0<t<1$ use $\lfloor t S_n\rfloor$ fine links along time. Let $K_n^{pq}(v,t)$ be the centered ratio with label $p$ at spatial displacement $v$ in the slice $B_n$ and label $q$ at the origin. Let $a_n(v)$ be the displacement in units of the spatial periods, and use counting **probability** on $B_n$. Set

```math
 b_n^{pq}(\chi,t)=|B_n|^{-1}\sum_v\chi(v)K_n^{pq}(v,t),\qquad
 w_n^p=b_n^{pp},\qquad
 G^{pq}(a,t)=\langle\eta_q(t),T(-a)\eta_p(t)\rangle .
```

Thus $G$ is the [continuous part](../../Lean/Wilson/WilsonSpaceOffsetBound.lean) of the spatial kernel at equal half-circle parameters. Matrix entries use the inner product linear in the second argument.

At each character $\chi$ the matrix $[b_n^{pq}]$ is positive semidefinite for any fixed finite list of labels on sufficiently fine lattices. Indeed apply [the spatial reflection form](../../Lean/Wilson/WilsonSpacePlaceBlock.lean) with indices $(p,v)$ and simultaneous split $\lfloor u/2\rfloor$ and parity $u\bmod 2$ at lag $u$. As in [the mixture proof](../../Lean/Wilson/WilsonSpaceBlendCenter.lean), multiply each label by its character weight and sum. The [mode identity](../../Lean/Wilson/WilsonSpaceBlendSignals.lean) gives precisely the displayed coefficients. Thus

```math
 |b_n^{pq}|^2\le w_n^p w_n^q,\qquad
 \sum_\chi w_n^p(\chi,t)=K_n^{pp}(0,t).
```

The latter is bounded on every compact interior time interval, uniformly along the tail of the subsequence.

Write $f_m(a)=e^{2\pi i m\cdot a}$ and $\chi_{n,m}=f_m\circ a_n$ for $m\in\mathbb Z^2$. By [the test-vector identity](../../Lean/Wilson/WilsonSpaceSourcePoint.lean) and [the projection argument](WILSON.md),

```math
 b_n^{pq}(\chi_{n,m},t)\longrightarrow B_m^{pq}(t)
 =\langle P_m\eta_q(t),P_m\eta_p(t)\rangle,\qquad
 G^{pq}(a,t)=\sum_m\overline{f_m(a)}B_m^{pq}(t).
```

The convergence for each $m$ is uniform on compact interior time intervals by the arbitrary-date convergence and compactness. The expansion converges absolutely and uniformly there, since the diagonal sums increase over finite boxes to the continuous functions $`\|\eta_p(t)\|^2`$, and Cauchy–Schwarz controls mixed tails. In particular the finite kernels converge weakly against any continuous spatial test by trigonometric approximation.

For $0<\delta<1$ take $`Q_n=\prod_{j=0,1}\{0,\ldots,\lfloor\delta L_j\rfloor\}`$ with $L_j$ the two slice lengths. Then

```math
 \lim_{\delta\downarrow0}\lim_n\left(
 K_n^{pp}(0,t)-|Q_n|^{-2}\sum_{x,y\in Q_n}K_n^{pp}(x-y,t)
 \right)=\|e_p(t)\|^2 .
```

Indeed the average multiplies $w_n^p$ by the squared absolute average of $\chi$ on $Q_n$. For $m_n(\chi)=\max_j L_j|\chi(e_j)-1|>0$ this multiplier is at most $4/(\delta m_n(\chi))^2$ by the [geometric sum](../../Lean/Wilson/WilsonSpacePlaceGeometric.lean). The bounded total power therefore allows passage to the limit at fixed $\delta$ through finite physical modes. Each limiting multiplier is the squared modulus of the average of $f_m$ over $[0,\delta]^2$, tending to one as $\delta\downarrow0$. This gives $`\sum_m B_m^{pp}=\|\eta_p(t)\|^2`$ for the iterated limit of the average. Subtract from the [sharp power](../../Lean/Wilson/WilsonSpaceLossIdentity.lean). Both limits hold uniformly on compact interior time intervals.

## 2. An exact mean-square criterion

Use the norm $`\|D\|_{2,n}^2=|B_n|^{-1}\sum_v|D(v)|^2`$. For a given label $p$, the following test is equivalent to convergence of its self-pair to $G^{pp}(a_n(\cdot),t)$ in this norm uniformly on compact interior time intervals.

```math
 \lim_{R\to\infty}\limsup_n\max_{\chi:\ m_n(\chi)>R} w_n^p(\chi,1/2)=0 .
 \tag{1}
```

The maximum on an empty set is zero. It suffices that either label pass (1) for the corresponding mixed pair to converge in the same way.

To see necessity, even convergence at the midpoint bounds every coefficient of the difference by its norm. The sampled $G$ has uniformly small high coefficients by uniform approximation by finite trigonometric sums. Indeed every frequency of each such approximation has bounded $m_n$.

For sufficiency use the following propagation fact. Along any subsequence and any moving characters $\chi_n$, if $w_n^p(\chi_n,1/2)\to0$, then $w_n^p(\chi_n,t)\to0$ uniformly on compact interior intervals. Otherwise pass to a subsequence with a violating time tending to an interior point. The [character weights](../../Lean/Wilson/WilsonSpaceBlendFrequency.lean) have absolute sum one, so [extraction](../../Lean/Wilson/WilsonSpaceBlendProfiles.lean) applies again and gives a continuous limit $H(t)$ for this centered diagonal mode with arbitrary time rounding. By [reflection positivity](../../Lean/Wilson/WilsonSpaceBlendCenter.lean),

```math
 |H((s+t)/2)|^2\le H(s)H(t)\qquad(0<s,t<1).
```

Since $H(1/2)=0$, the entire interval $(1/4,3/4)$ has value zero. Iteration covers $(0,1)$, a contradiction.

Apply propagation to any sequence of characters with $m_n\to\infty$. This makes (1) uniform in interior compact time intervals by contradiction. By Parseval, the squared spatial norm of the high-frequency part of $K_n^{pq}$ is bounded by

```math
 \left(\max_{m_n(\chi)>R} w_n^p(\chi,t)\right)\sum_{\chi} w_n^q(\chi,t).
```

The same bound holds with $p,q$ exchanged. For fixed $R$, the lower band is eventually exactly the fixed modes with $`2\pi\|m\|_\infty\le R`$ as in [the visible-mode test](WILSON.md). Their coefficients converge uniformly and the tails of $G$ are uniformly small. This proves sufficiency on the original joint subsequence.

## 3. Which modes can contribute to the error?

After one further common extraction there is a list of distinct moving characters escaping to infinity that accounts for the full squared spatial error for every pair of labels. No additional positivity or uniformity assumption is needed.

Order all characters at each depth by decreasing

```math
 h_n(\chi)=\sum_{p\ge0}2^{-p-1}
 \frac{w_n^p(\chi,1/2)}{1+\sum_\psi w_n^p(\psi,1/2)}.
```

Omit a label at a depth if its finite legality conditions fail, including any vanishing denominator. Every fixed label enters eventually, and $\sum_\chi h_n(\chi)\le1$. Denote rank $j\ge1$ by $\chi_{n,j}^*$, breaking ties arbitrarily. Use dummy characters for ranks not yet available. For any fixed label $p$, ranks $j>J$ have midpoint power at most $C_p/(J+1)$ once $n$ is large, with $C_p$ independent of $J$. Here and below bounds on ranks refer only to actual ranks. By the propagation fact the maximum power after rank $J$ tends to zero in the order $\lim_{J\to\infty}\limsup_n$, uniformly on compact interior time intervals.

Extract diagonally so each fixed rank is either eventually a fixed physical mode or has $`m_n(\chi^*_{n,j})\to\infty`$. This is possible because bounded bands have only finitely many integer representatives. Apply [joint extraction](../../Lean/Wilson/WilsonSpaceBlendProfiles.lean) to the countable labels $(p,j)$ with these character weights. Then

```math
 b_n^{pq}(\chi_{n,j}^*,t)\longrightarrow A_j^{pq}(t)
```

uniformly on interior compact intervals. All finite collections of ranks are eventually distinct. At every rank the limiting matrix is positive semidefinite and each diagonal entry is either identically zero or positive throughout the interval by propagation.

Let $D$ be the ranks escaping to infinity. Then on this extraction

```math
 \lim_n\|K_n^{pq}(\cdot,t)-G^{pq}(a_n(\cdot),t)\|_{2,n}^2
 =\sum_{j\in D}|A_j^{pq}(t)|^2,\qquad
 \sum_{j\in D}A_j^{pp}(t)\le\|e_p(t)\|^2 .
```

The first convergence is uniform on compact interior intervals. To prove it, Parseval and the high-rank maximum bound give convergence of $`\|K_n^{pq}\|_{2,n}^2`$ to $\sum_j|A_j^{pq}|^2$. Both the scalar product with the sampled $G$ and the sampled squared norm converge to $\sum_m|B_m^{pq}|^2$ by finite approximation. Every fixed physical mode with a nonzero limiting coefficient occurs among the bounded ranks. Indeed a nonzero mixed coefficient forces a positive diagonal coefficient, hence a positive limiting diagonal midpoint power. Its rank stays bounded. Within that finite list each rank has stabilized or escaped, so one rank must represent this mode eventually. Conversely fixed ranks of this type cannot duplicate one another. Subtraction gives the equality. For the inequality, each finite subset of $D$ contributes eventually only beyond any fixed frequency cutoff. Use the [escaped power identity](../../Lean/Wilson/WilsonSpaceLossIdentity.lean), then take the supremum over those finite subsets.

Thus some escaped power may contribute no mean-square error. The independent-site example in [the status note](WILSON.md) has precisely this behavior.

## 4. A drifting mode compatible with spatial reflection positivity

For a contrasting example take the same **independent** periodic spin chains as in [the status note](WILSON.md), one at every site of a square even slice of side $L$. This field is reflection positive in time by its positive transfer and on either spatial axis by independence of the two halves conditional on any fixed wall sites. Use odd $d$ with $d/L\to\rho\in(0,1/2)$ and let $Q$ be a centered $d\times d$ square. Define

```math
 \epsilon(v)=(-1)^{v_0+v_1},\quad
 Y_v=\frac{\tau}{d}\sum_{x\in Q+v}\epsilon(x-v)\sigma_x,\qquad
 W_v=c(1+\alpha\sin Y_v).
```

Here $0<\tau<1$, $0<\alpha<1$ and $0<c\le1/(1+\alpha)$. These tests are real, reflection symmetric about their own centers, bounded by one and supported on boxes of fixed positive limiting side. They have constant single mean $c$. Let $F$ be the single spin covariance at the chosen time lag, so $F\to\cosh(E(t-1/2))/\cosh(E/2)$. With $I=|Q\cap(Q+v)|$ and $b=\tau/d$, the centered pair is

```math
 K(v,t)=\tfrac12\alpha^2\epsilon(v)\cos^{2d^2}(b)
 \left[(1+F\tan^2 b)^I-(1-F\tan^2 b)^I\right].
```

Indeed use the difference of the cosines of $Y_v-Y_0$ and $Y_v+Y_0$ at the two dates. Each unshared site contributes $\cos b$. Each shared site contributes $\cos^2 b\pm\epsilon(v)F\sin^2 b$. The kernel vanishes exactly off the spatial overlap.

For $a=v/L$, $I/d^2$ approaches $`H(a)=\prod_j(1-|a_j|_{\mathbb T}/\rho)_+`$ uniformly. Expanding the two powers, $\epsilon(v)K(v,t)$ converges uniformly to the sampled envelope

```math
 \alpha^2 e^{-\tau^2}\sinh\big(\tau^2 H(a)\cosh(E(t-1/2))/\cosh(E/2)\big).
```

Its integral is positive. Thus the coefficient at the checkerboard character stays positive. Every fixed physical coefficient tends to zero by cancellation on adjacent columns and uniform continuity of the envelope. This gives a time-active sharp pair for which even the mean-square obstruction survives. The example tests the transfer and reflection assumptions alone.

For the actual YM–CS pair, [the small-square theorem](VISIBILITY.md) gives more. At every integer level, choose a sufficiently small side fraction and then a sufficiently small fixed period for the cubic torus. In each joint limit containing that square, [at least one fixed nonzero spatial Fourier mode](../../Lean/Signal/WSignedSpectrum.lean) detects time dependence. The mode may depend on the limit.

Detecting one mode does not bound the weight at arbitrarily high momenta. It remains open whether the YM–CS pair satisfies the mean-square criterion (1) or the [stronger condition for recovering the same-position correlation](DECOMPOSITION.md).
