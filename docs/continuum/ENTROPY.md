# Thermal entropy and the integrated second derivative

[One-radius theorem](../../Lean/Observables/EntropyRank.lean) · [Signed differences](../../Lean/Observables/EntropySigned.lean) · [Integrated criterion](../../Lean/Observables/EntropyIntegral.lean) · [Uniform separation](../../Lean/Observables/EntropySeparation.lean)

## The test

Let $f(s)$ be the continuum log partition function at time circumference $s>0$ and fixed spatial sides $X,Y$. Use unit coupling and reference length one. Define

```math
 S_f(s)=f(s)-sf'(s),\qquad
 I_f(T)=\int_T^\infty s f''(s)\,ds .
```

Both are unchanged by adding a multiple of $s$ to $f$. In the heat trace interpretation $S_f$ is the thermal entropy. The formal proof uses its displayed definition. It does not require a probability law on signed gauge-field histories.

At any nonnegative integer level fix a positive integer $r$ and a real $r<C<r+1$. For **each sufficiently small fixed** $t>0$, the following are equivalent.

**1.** The scalar thermal bound holds with ceiling $r$.

**2.** For **one** $R>0$, on the spatial square $X=Y=2R$, $S_f(tR)\le\log C$.

**3.** For every sufficiently large $R$, on the same family of squares, $S_f(tR)<\log C$.

**4.** For one $R>0$, if the exact top multiplicity on that spatial square is $j$, then

```math
I_f(tR)\le\log C-\log j.
```

The [entropy test](../../Lean/Observables/EntropyRank.lean) brackets $C$ by two intermediate constants in $(r,r+1)$. This is why equality in item 2 suffices even though the two-count lattice inequality is strict. This general argument gives an existential aspect threshold depending only on $r,C$. Rank one also has the explicit choices below. With $C=r+1/2$ one can instead prove item 4 for arbitrarily small fixed $t$, allowing $R$ to depend on $t$. See [physical_rank](../../Lean/Observables/EntropyIntegral.lean).

For example, if the spatial ground is simple and the target is rank one, an integrated response at most $\log(3/2)$ suffices at an admissible aspect. **The required interacting bound and simplicity are open.** A finite rank test alone also leaves excitation survival open.

## Rank one at an explicit aspect

Use a square of side $2R$ and time $T=R/v$. Choose **one entry** from either test column. The selected factor is $H$. The two columns have different factors because the tests measure different quantities.

| $v$ | Time | Adjacent $H$ | Doubled $H$ | Certified largest share $x$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | $R$ | $11/9$ | $1521/1373$ | $37/39$ |
| 2 | $R/2$ | $8/5$ | $128/89$ | $13/16$ |
| 3 | $R/3$ | $7/4$ | $121/73$ | $8/11$ |
| 4 | $R/4$ | $15/8$ | $800/449$ | $27/40$ |
| 8 | $R/8$ | $49/25$ | $242/125$ | $13/22$ |
| 16 | $R/16$ | $199/100$ | $121/61$ | $6/11$ |

The [adjacent table](../../Lean/Observables/EntropyConstants.lean) and the [doubled table](../../Lean/Observables/EntropyTwo.lean) are exact. Each of the following is equivalent to the scalar bound at rank one, at unit coupling and nonnegative integer level. Use some **fixed** radius $R>0$, with reference length one.

* **Adjacent.** Require $Z_m^{m+1}\le H Z_{m+1}^m$ on arbitrarily fine common meshes approaching the shape. Equivalently for existence of a radius, require $S_f(T)\le\log H$, or a simple fixed-area top and $I_f(T)\le\log H$. See [reading_power and choices_iff](../../Lean/Observables/EntropyChoices.lean).
* **Doubled.** Require $Z_m^2\le H Z_{2m}$ on arbitrarily fine common meshes approaching the shape. See [two_exact](../../Lean/Observables/EntropyTwo.lean), which allows any positive reference length. This test avoids a first difference of two large logs.

Here $am\to T$ and both spatial periods approach $2R$. Each pair uses the same spacing, spatial counts and action. The radius can differ between criteria. A weak limiting inequality at one radius need not imply lattice success at that very radius. The converses use sufficiently large radii and strict margins. No single finite lattice certifies the hypotheses.

**Example.** At $T=R$ it suffices to prove $9Z_m^{m+1}\le11Z_{m+1}^m$ or $S_f(R)\le\log(11/9)$. The [simpler convexity proof](../../Lean/Observables/EntropySquare.lean) gave $10$ in place of $11$. The binary argument nearly doubles the allowed entropy, from $0.10536$ to $0.20067$. The original [one_iff](../../Lean/Observables/EntropyOne.lean) and [consecutive_iff](../../Lean/Observables/EntropyPhysical.lean) remain valid. At shorter times the permitted factors rise, but the entropy can rise too.

All rows give a common decay rate strictly above $1/(10R)$ by [cooled_rate](../../Lean/Observables/EntropyImproved.lean) or [double_rate](../../Lean/Observables/EntropyDouble.lean). The [marked theorem](../../Lean/Observables/EntropyActive.lean) combines an adjacent pair with three readings on an independent refining and growing family. Given the adjacent test at $R$, a strict positive signal is equivalent to the active plane conclusions, including a unique clover vacuum and sharp mass $m_*R>0.1$. The required interacting estimates are open.

### Choosing an arbitrary factor

Fix any $1<H<2$. Set

```math
 x=\frac{1+\sqrt{(2-H)/H}}2,\qquad
 v\ \ge\ \max\left(1,\frac{\log 19}{\log(x/(1-x))}\right).
```

Then **either** test is equivalent to rank one with this same $H$ and $v$. The [adjacent formula](../../Lean/Observables/EntropyAspect.lean) and [doubled formula](../../Lean/Observables/EntropyTwo.lean) are sufficient bounds on $v$. The table uses sharper choices in individual cases. For example the formula allows $H=3/2$ at $v=3$ since $x/(1-x)=2+\sqrt3$ and $(2+\sqrt3)^3>19$.

### How the improvement works

Let $p_i$ be the heat weights at $T$ divided by their sum and $p=p_0$ the largest. With $s\ge1$, splitting off the first term gives

```math
 e^{f(sT)-s f(T)}=\sum_i p_i^s\le p^s+(1-p)^s .
```

At $s=1$ the two sides agree. Taking right derivatives gives [the binary bound](../../Lean/Observables/EntropyBinary.lean)

```math
 S_f(T)\ge h(p)=-p\log p-(1-p)\log(1-p).
```

This comparison differentiates two scalar functions and needs no termwise derivative of an infinite series. If $p=1$ the required share already holds. The inverse purity is at least $1/p$ and at most $e^{S_f(T)}$. Thus either cap with $H<2$ implies $p>1/2$.

* In the adjacent column $\log H\le h(x)$. [Strict decrease](../../Lean/Observables/EntropyShare.lean) of $h$ on the upper half gives $p\ge x$. The polynomial inequality used to check a rational $x=n/(n+m)$ is $H^{n+m}n^n m^m\le(n+m)^{n+m}$.
* In the doubled column $1/H\le\sum p_i^2\le p^2+(1-p)^2$ gives the [same share conclusion](../../Lean/Observables/EntropyPurity.lean) when $H(x^2+(1-x)^2)\le1$. This condition also suffices for the adjacent column by the elementary log inequality.

At time $vT=R$ the total weight divided by its largest term is at most $1+((1-x)/x)^v$. The [cooling calculation](../../Lean/Observables/EntropyCooling.lean) and [exact rows](../../Lean/Observables/EntropySteps.lean) give

```math
 9\left(1+\left(\frac{1-x}{x}\right)^v\right)^2\le10.
```

Hence purity at $R$ is at least $9/10$ and the four-thirds iteration applies. The general formula makes the powered ratio at most $1/19$. At every fixed positive aspect the reverse implication follows from [entropy convergence](../../Lean/Observables/EntropyRate.lean) and cancellation of the linear volume term.

## What the lattice measures

At time count $m$ and spacing $a$ let $B_m=\log\mathrm{Re}\ Z_m$ on the original signed lattice. Hold all other counts fixed during differencing. The [meter](../../Lean/Observables/EntropyMesh.lean) is

```math
 S_a(m)=(m+1)B_m-mB_{m+1}.
```

Exactly $S_a(m)<\log C$ is the consecutive-count test. At unit coupling for **every integer level**, $S_a(m)\to S_f(T)$ if $am\to T>0$ as the cutoff is removed. Both spatial periods may move toward any positive limits. With the sign convention of [Time differences](TIME-DIFFERENCES.md), for each fixed $q\ge0$ the [signed theorem](../../Lean/Observables/EntropySigned.lean) gives

```math
        D_a^q S_a(m)\longrightarrow (-1)^q S_f^{(q)}(T).
```

The proof first recovers the [priced log and all its differences](../../Lean/Observables/EntropyOrders.lean) and applies the discrete product rule to $B_m+am D_a B_m$. The linear price cancels **exactly** in this combination, before taking a derivative or a limit. At first order the identity reads

```math
       D_a S_a(m)=a(m+1)D_a^2 B_m \longrightarrow T f''(T).
```

An error estimate on each $B_m$ separately would need to control amplification by $m$. These arguments use the variation of a common transfer trace. The infinite integral in item 4 is taken **after** the fixed-torus limit. Convergence of finite stencils alone would not justify interchanging it with refinement.

## The exact ground term

At each fixed spatial pair write $\exp f(s)=\sum_i\lambda_i^s$ with the positive maximum repeated $j$ times. The heat list may also include zeros. For $N(s)=\exp(2f(s)-f(2s))$, convexity gives the [two-sided comparison](../../Lean/Observables/EntropyCold.lean)

```math
           \log N(s)\le S_f(s)\le \log N(s/2).
```

Both bounds converge to $\log j$ as $s\to\infty$. Also $(-S_f)'(s)=sf''(s)\ge0$ by convexity. The [improper integral theorem](../../Lean/Observables/EntropyCapacity.lean) proves integrability on every positive tail and the identity

```math
                       S_f(T)=\log j + I_f(T).
```

The same proof gives $`\int_T^U s f''(s)\,ds=S_f(T)-S_f(U)`$ for $U\ge T$. No thermodynamic assumption is needed for these fixed-area facts.

## What a split low band costs

Assume the scalar estimate with actual rank $d$, exponential rate $\mu$ and prefactor $A$. Choose $0<\delta<1$ and fix an aspect bound $K$. For all sufficiently large $L$, uniformly for $T,X,Y\in[L,KL]$, put

```math
 E(L)=2(1+2/\delta)A e^{-\mu(1-\delta)L}.
```

[Nearby secants](../../Lean/Observables/EntropySlope.lean) at $(1-\delta)T$ and $(1+\delta)T$ cancel the linear pressure and give [the rate](../../Lean/Observables/EntropyRate.lean) $|S_f(T)-\log d|\le E(L)$. Consequently

```math
 \left| I_f(T)-(\log d-\log j)\right|\le E(L),
 \qquad
 0\le\int_T^U s f''(s)\,ds\le2 E(L)\quad(T\le U\le KL).
```

Here $j$ is the **actual** top multiplicity at $X,Y$ and can depend on them. The [tail estimate](../../Lean/Observables/EntropyDefect.lean) and [finite-interval estimate](../../Lean/Observables/EntropyBand.lean) answer different questions. For instance, along a sequence with $d=2$ and $j=1$, the tail tends to $\log 2$ although every fixed comparable interval contributes exponentially little. Testing only comparable intervals could miss that splitting.

There is an [exact separation test](../../Lean/Observables/EntropySeparation.lean). Use $T=2m$ for positive integers $m$. Require, for each fixed $K$ and all sufficiently large $m$, uniformly over $X,Y\in[2m,2Km]$,

```math
                       I_f(2m)<\frac1{2d}.
```

This holds precisely when the first $d$ thermal levels coincide throughout those eventually large rectangles. Indeed a missing state costs at least $1/d$ in log multiplicity, by [the integer estimate](../../Lean/Observables/EntropyInteger.lean). Via the [cylinder theorem](../../Lean/Observables/LongChoice.lean) this is equivalent to a positive uniform separation above the exact ground in that family. It is stronger than the gap above the first $d$ levels. It makes no assertion that a given clover couples to one of those levels.
