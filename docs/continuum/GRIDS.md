# Two compatible grids suffice for all fixed tori

[Lean statement](../../Lean/Observables/MarginGrids.lean)

## The exact test

Choose coprime integers $\ell,m>1$ with $\ell$ odd. Fix $k\in\mathbb Z$. The following test for **both** factors is equivalent to `FixedTorusLimit g k R` for every $g,R>0$. This includes the normalized partition function, the prescribed means and the products of the six local fields at separated points with arbitrary allowed approximations. The test concerns the original signed regulator at unit coupling and level $|k|$.

For factor $`l\in\{\ell,m\}`$, order $n\ge2$ and label list $P$, choose $b>0$. Take integer counts $M_\alpha\ge2$, $F>0$ and fractional positions $A_i\in\mathbb R^3$. Set $L_\alpha=4M_\alpha/F$. Test only configurations with all $L_\alpha<b$ and some $c>0$ such that

$$
 c<L_\alpha<2c,\qquad
 \min_{i\ne j}\max_\alpha L_\alpha
       \ \mathrm{dist}(A_{i\alpha}-A_{j\alpha},\mathbb Z)
     >\frac{c}{4(n+1)} .
$$

At depth $d$ and parameter $u>0$ use

```math
 N_\alpha=M_\alpha l^d,\quad \beta=u l^d,\quad a=4/\beta,\qquad
 x_{i\alpha}=\lfloor N_\alpha\{A_{i\alpha}\}\rfloor .
```

Braces denote the fractional part. For $W_i=Y(1,x_i,P_i)$ require existence of the joint limit

```math
 \lim_{(u,d)\to(F,\infty)}
     \left\langle\prod_{i=1}^n
       4(\beta/4)^4\big(W_i-\langle W_i\rangle\big)\right\rangle.
```

Both expectations use the same signed weight on the box being tested. Each test can have its own limit. There is no rate or agreement hypothesis across grids. Joint convergence includes varying $u$, even for arbitrarily slow approach to $F$.

This equivalence is [`near_construction`](../../Lean/Observables/MarginGrids.lean). Necessity follows by taking compatible approximations in the full limit. The [construction](FIXED-TORUS.md) now gives this test for the interacting fields. The next reduction applies for sufficiently large odd factors and isolates one finite-grid estimate.

## Why this covers every lattice spacing

1. **Obtain compactness.** Take the first factor and $M=(22,22,22)$. For each of the eight choices of three fractions $1/8,7/8$, put one mark there. The periodic separation is one quarter of a side, so the configurations qualify. Since $8\nmid22\ell^d$, the upper site rounds to $N-1-\lfloor N/8\rfloor$. On every sufficiently high compact band $F\in[B,\ell B]$, joint convergence implies eventual uniform boundedness for each of the two required patterns of labels. Otherwise a violating sequence would have a cluster parameter $F$. [MarginShape](../../Lean/Observables/MarginShape.lean) and the cube criterion give `SliceControl`.
2. **Approximate arbitrary lengths at the same spacing.** Fix eligible limiting positions and periods. At resolution $j$ round the periods using spacing $4/(F l^j)$, then refine these integer counts by $l^{d-j}$ for $d\ge j$. The parameters for this compatible grid are $F l^j$ and $u l^j$. Strict inequalities persist for all large $j$. [JointDiagonal](../../Lean/Observables/JointDiagonal.lean) compares this sample to the canonical one at the same bare spacing using `SliceControl`. As $j,d\to\infty$ the error tends to zero jointly, using $\min(j,d)$ as the intermediate resolution. For each fixed large $j$ the compatible sample has a limit. The approximation proves a limit for the canonical sample at $(u,d)\to(F,\infty)$.
3. **Remove the dependence on the refinement factor.** Let $D(\beta)$ be the canonical reading. The first test gives limits of $D(u\ell^d)$ for $u\to F$, $d\to\infty$, for each $1\le F\le\ell$. Only the limit of $D(m^v)$ is needed from the second family after the preceding comparison. Coprimality gives irrational $\log m/\log\ell$. Ratios $m^v/\ell^d$ approach each $F$ with both exponents arbitrarily large. Along those ratios the sampled readings are identical, so all the limits coincide. Factor every large $\beta$ as $u\ell^d$ with $1\le u\le\ell$ and use compactness of this interval. [JointDepth](../../Lean/Observables/JointDepth.lean) proves this without a continuity assumption on $D$. The same-spacing comparison then admits every allowed approximation.

## Why the separation restriction is sufficient

[MarginLength](../../Lean/Observables/MarginLength.lean) treats circular distance exactly, including integer lifts. Fix $c$ and set $\delta=c/[4(n+1)]$. Begin with $c<L_\alpha<2c$ and separation greater than $\delta$. Extend the upper bound $B$ on one period at a time. Write $p=1/(n+1)$.

For any proposed time $T<(1+p/2)B$, translate all marks so their final time stamps lie below $(1-p)T$. The latest stamp plus $\delta$ is then strictly below $B$ since $\delta<pB/2$. For $T\ge B$ choose $q<B$ above both $c$ and the latest stamp plus $\delta$. For times just below $q$ the direct separations are unchanged and any path wrapping through the empty interval has length greater than $\delta$. Thus the short-gap data required by continuation are available within the original band. Continue to $T$ and undo the translation.

[MarginGrow](../../Lean/Observables/MarginGrow.lean) iterates this step in all three directions using cyclic permutation of the labels. Given any final separated configuration, choose $c$ small enough for its periods and separations and for $2c<b$. The argument reaches it. This is why the initial estimates can require a fixed separation **as a fraction of the length**, depending only on the order. It also explains the gain for the spatial exponential in the comparison proof. Volume is below $8c^3$, whereas the permitted minimum separation is proportional to $c$.
