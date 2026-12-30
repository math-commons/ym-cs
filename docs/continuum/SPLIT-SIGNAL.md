# Detecting an excitation when the low band splits

[Marked readings](FINITE-SIGNAL.md) · [Forward theorem](../../Lean/Observables/SplitReadings.lean) · [Equivalence](../../Lean/Observables/SplitNecessary.lean) · [Build](../BUILD.md)

**Conditional theorem, 25 December 2026.** At a prescribed thermal rank $d\ge2$, the four marked clover readings can still be confined to **one cube**, even with splitting among the leading transfer weights. The price is a stronger accuracy requirement on the two recurring **unmarked** comparisons. No exact pairing or control of marked matrix elements within the band is assumed.

At unit coupling, nonnegative integer level $l$ and reference length one, the [equivalence](../../Lean/Observables/SplitNecessary.lean) is

```math
 \exists n,\varepsilon\ \mathrm{SplitBudget}(l,d,n,J,\varepsilon)
 \quad\Longleftrightarrow\quad
 \mathrm{Prescribed}(l,d)\ \land\ \mathrm{Survives}(l).
```

Here $J\ge1$ is any fixed number satisfying $J^8\ge129d/128$. The first conclusion requires an adjusted continuum heat trace exponentially close to **that specific** $d$ uniformly on comparable tori. The second says the joint clover space contains an excitation above its entire invariant sector.

[Passing the test](../../Lean/Observables/SplitReadings.lean) gives the common infinite-volume theory, a positive physical gap at some rate $\alpha>0$, and between one and $d^2$ invariant dimensions. The numerical value of $\alpha$ and uniqueness of the vacuum remain undetermined in this result. The interacting inequalities below are open.

**Which excitation to test.** At every finite thermal rank, [three real two-point readings suffice](ELEMENTARY-SIGNAL.md). The excited clover sector is nonzero exactly when $C_{22}(2)-C_{22}(4)+C_{01}(2)>0$. Both contributions are nonnegative. Either a strictly positive mixed reading or a strict diagonal decrease will do.

## The rank-two case

For $d=2$ take $J=9/8$. Choose $n>0$ and $0<\varepsilon\le1/46$. Set $R=n/3$. Use the [same two placements and four signed readings](FINITE-SIGNAL.md) $V_A,V_B,W_A,W_B$ on the cube of side $2R$. Write

```math
 h(t;x,y)=d\log\left(\frac{Z(t,x,y)^2}{d\,Z(2t,x,y)}\right)
```

with time first and the full signed partition function. The panel subtraction cancels.

On the [initial common mesh](../../Lean/Observables/SplitPass.lean), require

```math
\begin{aligned}
 h(R;2R,2R)&\le\varepsilon^2,\\[0pt]
 |W_A|+\gamma&\le H^8,\qquad |W_B|+\gamma\le K^8,\\[0pt]
 |V_A-V_B|&\ge \tfrac{217}{16}(H+K)\varepsilon+\gamma
\end{aligned}
```

for some fixed $H,K\ge0$ and $\gamma>0$. The constant $217/16$ and the allowed upper endpoint for $\varepsilon$ are [checked in Lean](../../Lean/Observables/SplitNecessary.lean).

For every $k\ge0$ let $t=2^kR$, $\varepsilon_k=\varepsilon(128/729)^k$. The two [recurring tests](../../Lean/Observables/SplitMesh.lean) are

```math
 h(2t;t,2t)\ge-\varepsilon_k^2/64,\qquad
 h(2t;4t,t)\ge-\varepsilon_k^2/64.
```

Thus the tolerance for the count decays geometrically per doubling and as a power in physical length. The thermal-only criterion permits arbitrarily slow convergence.

Use the [prescribed fine meshes](FINITE-SIGNAL.md). The initial six inequalities and readings use one common spacing arbitrarily far into refinement. For each $k$ the two recurring comparisons must hold together arbitrarily far into refinement. They may use a different sequence for each $k$. With mesh spacing $a$, a period $m/3$ uses $m(2\lfloor1/(6a)\rfloor+2)$ ticks. Require exact doubling of the time count in the numerator and denominator comparison. Strict inequalities on the fixed continuum tori also suffice by [convergence at the initial box](../../Lean/Observables/SplitStrict.lean) and [at the recurring boxes](../../Lean/Observables/SplitLate.lean).

## Any prescribed rank

Use the same statements with

```math
 32J^3\varepsilon\le1,\qquad
 \varepsilon_k=\varepsilon/(4J^3)^k,\qquad
 C(J)=4(1+J+J^2)
```

in place of the rank-two smallness condition, sequence and coefficient $217/16$. In the first-to-last weight comparison, the choice $\eta_k=\varepsilon_k/(4\sqrt d)$ gives $d\eta_k^2/4=\varepsilon_k^2/64$. This converts a width estimate to the displayed lower count at the continuum limit. For the simultaneous bare test using convergence alone, leave strict slack in the two lower bounds.

## Why a sixth moment works

The [marked comparison](FINITE-SIGNAL.md) extends a period $2t$ to $4t$ while holding its two transverse periods fixed. If $|W|\le H^8$ on the smaller box, the eighth power bound grows by a factor at most $N(2t)=Z(2t)^2/Z(4t)$. The change in the ordinary expectation is bounded by

```math
 H\sqrt{\left|Z(2t)Z(6t)/Z(4t)^2-1\right|}.
```

For a split band $N(2t)$ can be close to $d$ even though division of every trace by $d$ would destroy the trace representation. The calculation below controls the second expression directly.

Write $e=\varepsilon_k^2\le1/1024$. At scale $t$ the three transverse pairs are $(2t,2t),(2t,4t),(4t,4t)$. For each the [two rectangle estimates](../../Lean/Observables/SplitCosts.lean) imply

```math
 h(t)\le5e,\qquad h(2t)\ge-5e/2.
```

Indeed the two spatial changes and cooling give the sharper upper bounds $e,25e/12,40e/9$ and a next main count at most $15e^2$. This fits $\varepsilon_{k+1}^2$ by the smallness hypothesis. For the first lower bound use $B\ge P_{\rm next}$ in $h(2t;2t,2t)=B-2A+2P$. The middle lower bound follows by monotonicity in time from $P_{\rm next}$. Apply the first identity one scale later using $h(2s;2s,2s)\le A(s)$ to bound $A(2t)$ below. This uses two future guards. The [iteration](../../Lean/Observables/SplitStep.lean) preserves every hypothesis.

Rescale the heat weights $w_i$ at time $t$ to $\sum_i w_i^2=d$. Write $D_j=\sum_i w_i^j$ and $u=2(\sum_i w_i-d)$. The [moment identities](../../Lean/Observables/SplitWeights.lean) give

```math
 u=2d(e^{h(t)/(2d)}-1)\le6e,\quad
 D_4=de^{-h(2t)/d}\le d+3e,\quad
 \frac{Z(2t)Z(6t)}{Z(4t)^2}=\frac{dD_6}{D_4^2}.
```

Use the same nonnegative quartic $Q(x)=x(x-1)^2(x+2)$ as in cooling. Its sum is $u+D_4-d\le9e$. This gives $D_4\ge d-6e$ and $w_i\le11/10$ for every $i$. On this interval

```math
 x^2(x^2-1)^2\le\tfrac85 Q(x).
```

Consequently $D_6-2D_4+d\le72e/5$. Since

```math
 dD_6-D_4^2=d(D_6-2D_4+d)-(D_4-d)^2,
```

the ratio exceeds one by at most $9e$. Nonnegativity of the difference follows from log convexity. This is the [sixth moment estimate](../../Lean/Observables/SplitSixth.lean). The [growth cost](../../Lean/Observables/SplitPrice.lean) also satisfies $N(2t)<129d/128\le J^8$.

Each side extension costs at most $3H\varepsilon_k$ and sends $H$ to $JH$. The three changes cost $3(1+J+J^2)H\varepsilon_k$. At the next scale the product of the size bound and the tolerance decreases by a factor of four. The [summed error](../../Lean/Observables/SplitLimit.lean) from the initial cube to infinite volume is at most $C(J)H\varepsilon$ per expectation. The thermal hypotheses already imply the [joint clover construction](INFINITE-CLOVERS.md). The strict initial difference therefore [survives in the limit](../../Lean/Observables/SplitSignal.lean).

## Why the test is necessary

Suppose the adjusted unmarked trace approaches $d$ with rate $\mu>0$ and the clover theory has an excitation. Choose the [initial tolerance](../../Lean/Observables/ReadTiny.lean) $`\varepsilon=32\,\mathrm{pref}(d)e^{-\mu R/2}`$. For large $R$, the [logarithmic count error](../../Lean/Observables/SplitClose.lean) at all the required shapes is strictly smaller than $\varepsilon^2/64$. At each doubling the [exponential tolerance](../../Lean/Observables/SplitTolerance.lean) decreases at least as fast as the required geometric sequence, starting at a sufficiently large $R$. Thus [all recurring comparisons](../../Lean/Observables/SplitRecurring.lean) hold.

The excitation supplies a fixed word for which the two limiting expectations differ. The [bounds on the reflected products](../../Lean/Observables/ReadOctet.lean) grow at most polynomially in $n$ and the initial tolerance beats every power. This gives the [strict marked comparison](../../Lean/Observables/SplitOctet.lean) for every sufficiently large $n$. The converse follows and the six initial readings require no change of word with the mesh.
