# Time derivatives of fixed-torus clover correlations

[Full differential](../../Lean/Observables/TimeCovariant.lean) · [Signed estimator](../../Lean/Observables/TimePhysicalLimit.lean) · [Continuity](../../Lean/Observables/TimeContinuous.lean) · [Period differences](../../Lean/Observables/TimeRoomPhysical.lean) · [Unmarked log](TIME-DIFFERENCES.md)

Consider a product of any finite number of the six reference-subtracted clovers at pairwise separated points of the torus. Use unit coupling, reference length one and a nonnegative integer level. Let $C(P,T)$ be either the real or the imaginary part of its continuum expectation at spatial lengths $X,Y>0$ and time circumference $T>0$. The plan $P$ records the labels and representatives of all insertion positions.

**These are unconditional fixed-volume results.** They use the signed theory, reflection and the [fixed-torus limit](FIXED-TORUS.md). No thermal rank, sector, survival or Gaussian short-distance assumption enters.

## What can be differentiated

| Variation | Hypotheses beyond separation | Conclusion |
| --- | --- | --- |
| Circumference with representatives held fixed | All time representatives fit in an open interval of length $T$ | [Every order](../../Lean/Observables/TimeRoomSlide.lean), with convergence of the corresponding signed lattice differences |
| Common time displacement of one entire equal-time layer | Include the whole layer modulo $T$ | [First derivative](../../Lean/Observables/TimeInsertion.lean) and convergence of a one-site difference at fixed count |
| One insertion time | Its time is distinct from every other time modulo $T$ | [First derivative](../../Lean/Observables/TimeInsertion.lean), even if other times coincide |
| All insertion times at fixed circumference | Pairwise distinct times modulo $T$ | [Strict Fréchet derivative](../../Lean/Observables/TimeGradient.lean), [operator-norm limit](../../Lean/Observables/TimeJoint.lean) of the site differences and [zero sum](../../Lean/Observables/TimeBalance.lean) of the components |
| All insertion times and the circumference together | Pairwise distinct times modulo $T$, arbitrary representatives | [Fréchet derivative](../../Lean/Observables/TimeCovariant.lean) and [operator-norm limit](../../Lean/Observables/TimePhysicalLimit.lean) after changing representatives as below |

The [period derivatives](../../Lean/Observables/TimeMotion.lean) and [full first differential](../../Lean/Observables/TimeContinuous.lean) are jointly continuous as all three lengths and all positions move in their respective domains. These are continuity statements in the spatial parameters. The argument does not differentiate spatial coordinates. It also leaves higher mixed derivatives, splitting a coincident time layer, and collision limits open.

## Lattice definitions and signs

Use the fine-mesh filter of the fixed-torus construction. Let integer site representatives $E_j$ and counts $M,b,c$ track the physical data, so $a E_j\to P_j$ componentwise and $(aM,ab,ac)\to(T,X,Y)$. The spatial counts in the formal statement are [beams](../../Lean/Observables/BoxRealSide.lean) bounded below by two. All the formulas use the normalized, reference-subtracted [signed moment](../../Lean/Observables/TimeRoomSites.lean) at spacing $a$. Denote a real component by $C_a(E,M)$. Use exactly the same sites and spatial counts throughout each period stencil. With $D_a H(M)=(H(M)-H(M+1))/a$,

```math
  D_a^q C_a(E,M)\longrightarrow (-1)^q\,\partial_T^q C(P,T),\qquad q\ge0.
```

In particular the **forward** quotient at order one converges to the ordinary positive-sign derivative. The sites need not be a prescribed rounding of the limiting points. Rounding them anew as the circumference changes would give a different stencil.

For a group $S$ let $P+uS$ increase just its time coordinates by $u$. At fixed count the estimator is

```math
  \frac{C_a(E+1_S,M)-C_a(E,M)}a ,
```

where $1_S$ shifts the indicated times by one lattice site. Every point is read modulo the corresponding lattice periods. No time interpolation, polynomial cutoff or division by a local determinant is needed to define this reading.

## Why a group derivative is a difference of period derivatives

First choose representatives $P$ for which both $P$ and $Q=P-TS$ fit in open intervals of length $T$. The intervals can differ. Periodicity gives

```math
 C(P+uS,T+u)=C(Q,T+u),\qquad C(P,T)=C(Q,T).
```

Subtract the change of period at $P+uS$ from the first difference on the right. The [moving secant estimate](../../Lean/Observables/TimeMovingSlope.lean) gives the period derivative at $P$ on either side of zero. Thus [the relative derivative](../../Lean/Observables/TimeRelative.lean) is

```math
  \left.\frac{d}{du} C(P+uS,T)\right|_{u=0}
        =\partial_T C(Q,T)-\partial_T C(P,T).
```

On the lattice, the representatives $E-(M-1)1_S$ agree with $E$ modulo $M-1$ and with $E+1_S$ modulo $M$. Subtract two [one-step period changes](../../Lean/Observables/TimeLatticeShift.lean) to obtain exactly the site difference. The [cut construction](../../Lean/Observables/TimePacket.lean) puts a full equal-time layer at either end of a common interval. Its other marks occupy the open interior. The same cuts continue to work for small independent perturbations, giving a continuous derivative.

For distinct times let $g_j$ be the single-site derivatives. A [uniform error estimate](../../Lean/Observables/TimeCoordinate.lean) and a [telescoping path](../../Lean/Observables/TimeVector.lean) through the coordinates give the strict differential $\sum_j g_j h_j$. Translating all marks together leaves the reading unchanged, so $\sum_jg_j=0$. The sum of the individual lattice quotients [tends to zero](../../Lean/Observables/TimeBalance.lean). No exact finite-mesh cancellation of those separate quotients is required.

## How to recover the full differential in arbitrary coordinates

Choose integers $b_j$ so that the time representatives of $Q=P+bT$ lie in one open interval of length $T$. Wind **only** the time coordinates. For a period increment $d$ and time increments $h_j$, the increments in this chart are $d,h_j+b_jd$. Consequently

```math
     dC(P,T)[d,h]=\partial_T C(Q,T)\,d+\sum_j g_j(Q,T)(h_j+b_jd).
```

At each mesh take $E'_j=E_j+b_jM$ in time. Compute the ordinary period quotient at $E'$ held fixed and the separate site quotients at count $M$. Combine them with the displayed coefficients. This uses a common base reading, one extra time count and one shifted reading per insertion. [The estimator](../../Lean/Observables/TimePhysicalLimit.lean) converges in operator norm for **any** such chart. Both real components use one choice of representatives. The extra term $b_jd$ matters when the period varies.

## Why all pure period derivatives survive removal of the cutoff

Translate the representatives into $(0,R)$ with $R<T$. Choose a count $r$ tracking $R$ and put $N=r+2$. If $B$ is the log partition sequence at the given spatial counts, define

```math
 F(m)=\exp(B(m)-mB(N)/N),\qquad
 G(s)=F(N+s)\,C_a(E,N+s).
```

The linear price cancels from $F$. For $m\ge2$ it is a sum of unit-coefficient powers $\lambda^m$ with $0\le\lambda\le1$. The [reflected comparison](../../Lean/Observables/TimeRoomJoint.lean) for any finite real coefficients and nonnegative integer shifts gives

```math
  \left(\sum_i x_iG(s_i)\right)^2
       \le H_a \sum_{i,j} x_ix_j F(2+s_i+s_j).
```

Here $H_a$ uses the reflected product in a separate box of time count $2r+2$. Its [boundedness](../../Lean/Observables/TimeRoomNorm.lean) follows from the separated fixed-torus limit and the anchored trace. Only this auxiliary box is doubled. The original time circle can be arbitrarily short subject to $R<T$.

Use [finite difference coefficients](../../Lean/Observables/TimeWeights.lean) in the comparison. The power expansion on the right becomes a sum of squares weighted by $\lambda^2$. Each unsquared factor for an order $q$ difference is $\lambda^s((1-\lambda)/a)^q\ge0$. Bounding the sum of squares by the square of the sum gives [domination](../../Lean/Observables/TimeBound.lean)

```math
             |D_a^q G(s)|\le K D_a^q F(s),\qquad s\ge2 ,
```

with a common finite $K$. Both $KF+G$ and $KF-G$ have nonnegative differences of every order. Their sum has a smooth limit. [Supporting slopes](../../Lean/Observables/TimeSupport.lean) and [ordered secants](../../Lean/Observables/TimeSplit.lean) force each limit to be differentiable, since the sum cannot have a corner. [Induction](../../Lean/Observables/TimeSandwich.lean) repeats this after every difference. Finally divide by $F(N+s)$ and [remove the shift](../../Lean/Observables/TimeRoomPhysical.lean). Joint continuity follows by [diagonal selection](../../Lean/Observables/TimeDiagonal.lean) using moving placements.

All statements concern the clover hierarchy on separated configurations. They give no decay estimate uniform in the volume and do not decide whether any excitation survives in the plane.
