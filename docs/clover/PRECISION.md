# Five-box precision and the cost of aspect

The following are sufficient conditions on the **interacting signed theory**. The estimates on the readings remain open. The proofs after those estimates are new extensions of [Jensen](../finite-level/JENSEN.md) and [the translated Wilson identities](../finite-level/WILSON-PROOF.md). Throughout, $r\ge1$ is the rank ceiling and $F_{abc}$ is the log of the exact integrated partition value at shape $(a,b,c)$, in a common volume convention.

## Same five boxes, same count

Take $\gamma=(8F_{111}-F_{222})/7$ and $J=F_{111}+3F_{113}+3F_{133}+F_{333}-8F_{222}$. Suppose that on arbitrarily fine common meshes of a fixed isotropic schedule at level $k$,

```math
 e^\gamma\le r+1/8,\qquad J\le 2^{-108}(r+1)^{-9}.
```

[Frequent.scalar and Frequent.plane](../../Lean/Clover/ShortPass.lean) give the thermal bound at $r$ and the infinite-volume clover construction. [Trial activity](../../Lean/Clover/ShortReturn.lean) gives the gap at $r=2k$ when the trial is at the same positive level with dilation at least two. These hypotheses do not require a complex contour history.

The power $2^{-108}$ gives exactly $2^{22}=4{,}194{,}304$ times the previous sufficient tolerance. The gain comes from retaining more of the numerical room in the three positive-moment estimates and the enlargement of the translation grid. The dependence on rank at aspect three is unchanged. [Rounding](../../Lean/Clover/ShortRounding.lean) uses the original sufficient mesh size. [The corner errors](../../Lean/Clover/ShortEdges.lean) are at most $520$ times the new tolerance in log units from above. After subtracting the original bulk slope, the center is exact. Convexity of each ordinary power sum and three reflections give an absolute error at most $7\cdot1040(r+1)$ times the tolerance on the initial cube. Put $S=2^{14}(r+1)^2$. [The growth factor](../../Lean/Clover/ShortGrid.lean) through all three directions is bounded by $8^3(3S^2)^2$. The product still fits the required $2^{-26}$. [The translated seed](../../Lean/Clover/WideSeed.lean) feeds the original enlargement argument.

For the capped comparison, [Charts.relaxed](../../Lean/Clover/ShortCriterion.lean) has the same preliminary choices and late chart requirements as [Charts.terminal](../../Lean/Clover/HaarCriterion.lean). [ShortLate](../../Lean/Clover/ShortAfter.lean) keeps the same signed prices and the count bound $3r/4$. It now accepts $2^{-109}(r+1)^{-9}$ for the five-shape deficit or the eight-shape cost on the logged cap traces. [The comparison proof](../../Lean/Clover/ShortReturn.lean) uses the old, smaller estimate on the error between genuine and cap traces. The larger tolerance is spent only on the measured combination.

## Varying the outer length

Let $m$ be a fixed positive odd integer, $L=3m$, and $c=(L+1)/2$. The five readings now occur at $111$, $11L$, $1LL$, $LLL$, and $ccc$. Put $p=r+1$,

```math
 G=\frac{L^3 F_{111}-F_{LLL}}{L^3-1},\qquad
 J_L=F_{111}+3F_{11L}+3F_{1LL}+F_{LLL}-8F_{ccc}.
```

The [variable-length criterion](../../Lean/Clover/SpanThermal.lean) asks, simultaneously on arbitrarily fine common meshes, for $e^G\le r+1/8$ and

```math
 J_L\le
 \begin{cases}
 m^4/(2^{82}\cdot17500\cdot1536^2\, p^9),& m<S,\\[0pt]
 1/(2^{26}\cdot17500\,p),&m\ge S .
 \end{cases}
```

[SpanPrecision](../../Lean/Clover/SpanPrecision.lean) verifies the formulas. The abrupt jump at $S$ is a feature of the proof. At that length no extrapolation is needed. The conclusion is the thermal rank bound and [the plane and conditional gap](../../Lean/Clover/SpanThermal.lean). Here $G$ uses the outermost cube even for $m=1$. The first theorem above is preferable at the original aspect when the original count is available.

### Examples of sufficient precision

For $k=100$ and $r=200$, the following are rounded values of the formulas. These are illustrations of the demands on the estimates. They give no evidence that level 100 passes the tests.

| Readings | Largest side in units of the shortest | Maximum deficit |
| --- | ---: | ---: |
| Original cap comparison | 3 | $6.86\cdot10^{-61}$ |
| Relaxed cap comparison | 3 | $2.88\cdot10^{-54}$ |
| Exact, original count | 3 | $5.75\cdot10^{-54}$ |
| Exact, outer count and $m=101$ | 303 | $9.73\cdot10^{-49}$ |
| Exact, outer count and $m=201$ | 603 | $1.53\cdot10^{-47}$ |
| Exact, outer count and $m=S+1$ | 1,985,789,955 | $4.24\cdot10^{-15}$ |

Only the first three tests here have the original shape set. The varying-aspect analysis applies directly to the genuine uncut readings. The small-box cap comparison uses a uniform bound on the number of faces which does not extend as stated to arbitrary $L$.

### Proof of the varying-aspect result

1. [Decompose](../../Lean/Clover/SpanBend.lean) $J_L$ as a positive sum of longitudinal midpoint deficits. [The full chord bound](../../Lean/Clover/SpanChord.lean) holds at every integer cut. [Across each strip](../../Lean/Clover/SpanAcross.lean) this gives curvature at most $3J_L$ for each of the first three time lengths. [The actual Wilson mesh](../../Lean/Clover/SpanMesh.lean) then gives an integer approximating the exponential of the interpolated log multiplicity at each intermediate site.
2. [The three endpoint intercepts](../../Lean/Clover/SpanIntercept.lean) $P_{xy}=(L F_{1xy}-F_{Lxy})/(L-1)$ at $xy=11,1L,LL$ have weighted average $G$ with weights $L^2,L,1$. Each differs from $2F_{1xy}-F_{2xy}$ by at most $J_L$. At least one endpoint therefore has count at most $\exp(G+J_L)$. [Pinning from one end](../../Lean/Clover/SpanPin.lean) prevents the rounded integer from changing at the next site. This works in [either direction](../../Lean/Clover/SpanChain.lean), so a single count ceiling suffices on the two adjoining strips. The [mesh size](../../Lean/Clover/SpanPinned.lean) can depend on $r,L$. [All three intercepts](../../Lean/Clover/SpanNear.lean) lie within $601J_L$ of $G$.
3. Subtract $`a\,xyz`$, where $a=(F_{LLL}-G)/L^3$. [Backward interpolation](../../Lean/Clover/SpanBackward.lean) controls the log error on the four corners. [The midpoint identity](../../Lean/Clover/SpanExponent.lean) gives a lower bound $\exp(G-602J_L)$ at the center. [The five values](../../Lean/Clover/SpanClause.lean) now meet a one-sided test, with the common scalar and pressure chosen at this mesh.
4. [Positive power sums](../../Lean/Clover/WideCorners.lean) control every intermediate value from above. [Three reflections](../../Lean/Clover/WideMiddle.lean) cost a factor of seven in absolute error for the lower bound. [Resampling](../../Lean/Clover/WideResample.lean) on multiples of $m$ and using neighboring samples controls each longer axis. For the [required shapes](../../Lean/Clover/WideGrid.lean) $tx\le3S$ and $y\le S$. The net multiplier in absolute error is at most $[1536(S/m)^2]^2$ for $m<S$ and exactly one as a bound for $m\ge S$.
5. [Reweighting each ordinary heat list](../../Lean/Clover/WideNormalize.lean) leaves the same volume multiplier on both sides of a [translated exchange](../../Lean/Clover/WideShift.lean) or [rational recut](../../Lean/Clover/WideRational.lean). A weight above one half remains above one half at the required powers by [the third-moment argument](../../Lean/Clover/WidePower.lean). [The same odd exclusion](../../Lean/Clover/WideExchange.lean) thus transfers to every even width in the initial grid. [WideTest](../../Lean/Clover/WideTest.lean) supplies the plane implication from these five one-sided bounds on the actual readings.
