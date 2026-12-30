# A directed energy band for the Wilson mode

[BandSignal.uniform_momentum](../../Lean/Signal/WSignalUniform.lean) strengthens the [fixed Fourier signal](SIGNAL.md). On each admissible cube it places a strictly positive amount of the selected mode's spectral measure inside a bounded interval separated from zero. The interval, lower bound and finite frequency list are fixed before selection of the continuum subsequence. There is also a uniform one-step estimate on every sufficiently fine lattice. The [sharp pair inherits the same interval](VISIBILITY.md).

## Statement and units

Use the uncut, mean-normalized connected square responses of [SIGNAL.md](SIGNAL.md). Take a sufficiently large odd dilation, a fixed nonnegative integral level and a sufficiently large terminal side $10h$. Choose an exponent in $(0,1)$ for the bound near coincident times. For each sufficiently small side fraction $\alpha>0$, fix any sufficiently small period $z>0$. Include probe $10\alpha$ in the spatial test construction. The limiting square has side $\alpha z$ in units of $4/g_3^2$.

There is a finite list of integer characters with odd first coordinate. In every torus test limit on this schedule some $m$ on the list has the following properties, with common constants $0<c<1/2$, $0<r<w$, $\gamma>0$ and $\varepsilon>0$. Write $C_m(t)$ for the centered response at time fraction $t$ and $G_m(s)=\Re C_m(1/2+s)$. Its [unique positive finite measure](../../Lean/Signal/WSignalWaveLaw.lean) satisfies

```math
 G_m(s)=\int_{\mathbb R}e^{sE}\,d\nu_m(E),\qquad |s|<1/2 .
```

This follows by restricting the joint positive array to one label and applying [bilateral Laplace reconstruction](../../Lean/Wilson/WilsonArrayLaw.lean). With this sign convention,

```math
 \nu_m((-w,-r))\ge\varepsilon,\qquad
 \nu_{-m}((r,w))\ge\varepsilon .
```

In fact [the two laws are reflections](../../Lean/Signal/WSignalReflect.lean), by exchanging the dates and using uniqueness. The variable $E$ is the signed energy difference times $z$. The negative sign selects an orientation of the difference. The physical magnitude lies between $r/z$ and $w/z$ on the detected interval. The estimate leaves the rest of the spectrum unrestricted, including any stationary atom or accumulation at zero. It gives no spectral gap, infinite-volume result or level-uniform scale.

## Quantitative argument

The selected mode has $C_m(t)-C_m(1/2)\ge\gamma$ at $t=c$. The argument also applies when this gain is known only at some $t\in[c,1/2)$. Take $B>0$ bounding $G_m(0)$ and $G_m(c/2-1/2)$ from above, using the [common interior majorant](../../Lean/Signal/WSignalCeiling.lean). Set

```math
 q=\frac{\gamma}{4B},\qquad r=2\log(1+q),\qquad
 w=r+1+\frac{2|\log q|}{c},\qquad
 \varepsilon=\frac{\gamma}{2e^{w/2}} .
```

For $E\ge-r$ the integrand at $t-1/2$ is at most $e^{r/2}$. For $E\le-w$ bound it by $e^{-wc/2} e^{(c/2-1/2)E}$. On the intervening interval it is at most $e^{w/2}$. Thus [integration and subtraction of midpoint mass](../../Lean/Signal/WSignalDirected.lean) give

```math
 \gamma\le (e^{r/2}-1)B + e^{-wc/2}B+e^{w/2}\nu_m((-w,-r)).
```

The first two terms each cost at most $\gamma/4$.

## Earlier dates and derivatives

[DirectedMode](../../Lean/Signal/WSignalDescribe.lean) gives more than detection at a date depending on the limit. Every $0<t\le c$ satisfies

```math
 C_m(t)-C_m(1/2)\ge\gamma,\qquad G_m'(t-1/2)<-2\gamma .
```

Convexity extends the gain to earlier dates. The slope bound follows from the secant to the midpoint. For every integer $j\ge0$ and $|s|<1/2$,

```math
 G_m^{(2j)}(s)\ge \varepsilon\,r^{2j}e^{-w/2}>0 .
```

Indeed the [derivative formula](../../Lean/Signal/WSignalEvenMoments.lean) integrates $E^{2j}e^{sE}$. Restriction to the detected band gives the bound. Each even derivative is analytic and strictly convex on the open strip of real shifts. These are continuum statements in fractional time. They require neither differentiating a lattice limit nor convergence of lattice finite differences.

## The same finite list before extraction

For every sufficiently large $N$ along the refinement, one $m$ from the list satisfies both bounds for **all** integers $0\le j\le cN$,

```math
 C_{N,m}(j)-C_{N,m}(N/2)>\gamma,\qquad
 N\big(C_{N,m}(j)-C_{N,m}(j+1)\big)>2\gamma .
```

Here the response is the real diagonal Fourier power. On the lattice the argument of $C_{N,m}$ counts time steps. The factor $N$ rescales a first difference to fractional time.

The [finite detector](../../Lean/Signal/WSignalGridTest.lean) first gives an increase $>\gamma$ at some $cN\le u<N/2$, with $c=\delta^2$ from the spatial bump. Applying the [two-date reflection inequality](../../Lean/Signal/WSignalAdjacent.lean) with weights $(1,-1)$ at either parity gives $2C(j+1)\le C(j)+C(j+2)$ for $0\le j\le N-3$. Thus all drops up to $u$ are at least the average drop from $u$ to $N/2$, which exceeds $2\gamma/N$. This proves [both bounds](../../Lean/Signal/WSignalPropagate.lean), including the first step.

The winning label may vary with the lattice. On any converging subsequence at least one label wins infinitely often. For **each** such label, taking $j=\lfloor cN\rfloor$ on its winning indices proves the continuum gain at the same prescribed $c$. [StableTail](../../Lean/Signal/WSignalJoint.lean) transfers this to the directed band and derivative estimates above. The finite-step bound at $j=0$ requires no continuum contact value.
