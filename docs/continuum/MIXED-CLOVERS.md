# Off-diagonal clovers have no stationary component

The two- and eight-insertion comparison transfers a short-distance input from fixed cubes. The Wick criterion specifies sufficient coefficients for activity in every visible sector. Their interacting values remain open.

[Large distances](../../Lean/Observables/RayInfrared.lean) · [Small distances](../../Lean/Observables/RayUltraviolet.lean) · [Clustering](../../Lean/Observables/RayCluster.lean) · [Order of limits](../../Lean/Observables/RayOrder.lean) · [Three readings](ELEMENTARY-SIGNAL.md) · [Build](../BUILD.md)

**Conditional theorem, 25 December 2026.** Assume the [scalar trace estimate](INFINITE-CLOVERS.md) at any finite thermal rank. We use coupling one, nonnegative integer level and unit reference length. The common clover Hilbert space may have several independent invariant states.

For a label $p$ let $R_p(t)$ denote the **magnitude** of the plane two-point function for that same label at times $\pm t$ at one spatial location, $t>0$. The separation is $2t$. Reflection positivity gives $R_p(t)=\|v_p(t)\|^2$, where $v_p(t)$ is the corresponding one-point state. The raw expectations for $01,02,12$ are respectively $R_{01},-R_{02},-R_{12}$. In the notation of the [three-reading test](ELEMENTARY-SIGNAL.md), $R_{01}(1)=C_{01}(2)$.

* For $p=01,02,12$, at any spatial point and height $t>0$, $v_p(t)$ is [orthogonal to every invariant vector](../../Lean/Observables/RayOrthogonal.lean). The one-point expectation is zero.
* For **every** rate $\mu>0$ valid on the orthogonal complement and $0<s\le t$,
  $$
  R_p(t)\le e^{-2\mu(t-s)}R_p(s).
  $$
  With any positive-time word $X$ moved forward by $u\ge0$, the magnitude of the reflected joint moment with the singleton at height $s$ is at most $e^{-\mu u}\sqrt{R_p(s)\operatorname{Var}(X)}$. The variance is the reflected norm squared after removing the mean. No subtraction from the joint moment is needed.
* Either all three $R_p$ vanish at every positive time or [all three are strictly positive](../../Lean/Observables/RayLabels.lean) at every positive time and **all diverge to infinity** as $t\downarrow0$. Positivity of any one at any time proves that an excitation survives. An excitation is also possible through the diagonal channel. These results do not select which case holds for the interacting regulator.
* On spatial bases with both periods between $2n$ and $2Mn$ for fixed $M$, $n\to\infty$, the off-diagonal **one-point** functions have the same zero limit when time is taken to infinity first or the period takes arbitrary values $T\ge2n$. [The proof](../../Lean/Observables/RayOrder.lean) covers split thermal rank via the [wordwise variance criterion](ORDER.md). This last statement does not extend the order theorem to arbitrary products at split rank.

**Exact gap.** Under the scalar and excitation hypotheses, [five readings per rational trial word](EXACT-GAP.md) give the largest common decay rate by an infimum. A simultaneous test of any proposed rate allows arbitrary growth of the trial list. At rank one all three periods and the cutoff may vary independently.

## Why the stationary component disappears

Let $K_p(x,t)$ be the real part of the inner product of two singleton vectors of height $t$ separated horizontally by $2x$. Use the first spatial direction for $p$ and the second for its cyclic image $q$. For $p=01$ the two labels have opposite time-reflection parity. The same is true when $q=01$ and $p$ is its cyclic predecessor. [Cyclic rotation and translation](../../Lean/Observables/RayFlip.lean) give

$$
K_p(x,t)=-K_q(t,x)\qquad(x,t>0).
$$

One may interchange the partners and their chosen spatial directions. At fixed $t>0$, $K_p(x,t)\to R_p(t)$ as $x\downarrow0$ by separated continuity. Contraction applied to the sum and difference of the two singleton vectors gives [the increment bound](../../Lean/Observables/RayLoss.lean)

$$
|K_p(x,t)-K_p(x,s)|\le R_p(s)-R_p(t),\qquad 0<s\le t.
$$

Choose $N\ge2$ copies of the **partner** at height $u>0$ spaced by $2s$ along its spatial direction. For $1\le j<N$ the overlap at distance $2js$ is $-K_p(u,js)$ and is at most
$-R_p(Ns)+R_p(s)-K_p(u,s)$. Expand the [squared norm of the sum](../../Lean/Observables/RaySum.lean). Its $N$ diagonal terms and $N(N-1)$ off-diagonal terms imply

$$
\boxed{R_p(Ns)\le\frac{R_q(u)}{N-1}+R_p(s)-K_p(u,s).}
$$

First fix $s$ and choose $u$ small enough to make the increment small. Then increase $N$. Monotonicity gives $R_p(t)\to0$. A time translate has the same inner product with every invariant vector as the original singleton. Its norm tends to zero, so all these inner products vanish. This argument uses neither a multiplicity count nor vacuum uniqueness.

## Why a nonzero channel is singular

Suppose $R_p(t)\le B$ for every $t>0$. For $0<u\le s$ the same increment bound and sign change give

$$
R_p(s)+K_p(x,s)+K_q(u,x)\le R_p(u)\le B.
$$

Take $u\downarrow0$ at fixed $x>0$. The third term tends to $R_q(x)\ge0$. Drop that term and send $x\downarrow0$ to obtain $2R_p(s)\le B$. Iterate the halving of $B$. This forces $R_p$ to vanish. Returning to the same inequality with bound zero gives $R_q=0$ as well. The two parity pairs link all three off-diagonal labels.

Conversely a nonzero reading rules out any such bound. Monotonicity then gives divergence at zero. [Injectivity of the positive-time evolution](../../Lean/Observables/ElementaryFlow.lean) rules out a zero at any later time. All limits above approach through separated points. No coincident product or quantitative power law has been assumed.
