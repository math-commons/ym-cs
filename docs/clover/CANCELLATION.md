# Testing the signed variation at the terminal scale

[The latest criterion](SCALAR.md) uses degree proportional to the terminal coupling. It reduces the required variation price to a signed circuit estimate or a sum of conditional marginal estimates, retaining the separate history and finite-size hypotheses.

[Charts.replica](../../Lean/Clover/ReplicaCriterion.lean) needs one extra **real number per shape** in place of the unknown cap price. Its definition uses no chart or trimming choices. It has to be estimated for the interacting projected density. This document separates that question from the implications now proved in Lean.

## The proposed reading

Let $F$ be the density of the [actual unrestricted observation](../../Lean/FiniteLevel/LevelTrail.lean) on the terminal links, obtained by $n$ exact pushes, and let $Z_*=\int F$. Its trace equals the [microscopic signed trace](../../Lean/FiniteLevel/LevelObservation.lean) on the fine torus and is nonzero. Use the original product Haar probabilities. Write $\beta$ for terminal coupling, $S=\sigma\beta$ and $N=\lceil\beta^{10}\rceil$. Put $d(A)=1-\Re\ \mathrm{tr}(A)/2$ for one link in the fundamental representation of $SU(2)$.

```math
 \mathcal E_N =
 \int dW\,\overline{F(W)}
 \int dV\, F(V) \prod_e \left(1-\frac{d(V_e W_e^{-1})}{2}\right)^N .
```

The [test](../../Lean/Clover/ReplicaRecord.lean) is

$$
                    \mathcal E_N \ \le\ e^{S/4}|Z_*|^2 .
$$

This compares independent copies with opposite complex phases. Here $N$ can be large. It is a sufficient degree and no optimality or numerical feasibility claim follows.

For a link $g$ let $u(g)$ be the real vector formed from $1$ and the four real components of its first row, divided by $\sqrt{2}$. The [one-link identity](../../Lean/Clover/ReplicaBasis.lean) is
$1-d(gh^{-1})/2=\langle u(g),u(h)\rangle$. Let $a(V)=\bigotimes_e u(V_e)^{\otimes N}$. Its [norm is one](../../Lean/Clover/ReplicaTensor.lean). [Expanding both integrals](../../Lean/Clover/ReplicaCopies.lean) gives exactly

```math
 \mathcal E_N = \sum_t \left|\int F(V)a_t(V)\,dV\right|^2\ge0.
```

Thus Cauchy–Schwarz gives the bound $e^{S/8}|Z_*|$ on **every** translated polynomial average, with no rank factor. The finite tensor has $`5^{N\,\#\mathrm{links}}`$ coordinates as written. It is the double integral that permits stating just one test.

## An alternative with sharp balls

[Charts.probed](../../Lean/Clover/ProbeCriterion.lean) instead tests all centres $W$. It needs

```math
 \left|\int_{\{V:\,d(V_e W_e^{-1})\le\beta^{-8}\ \forall e\}} F(V)\,dV\right|
 \ \le\ e^{S/8} |Z_*|.
```

These are unnormalized integrals. The proof for the two-copy version uses **polynomial weights** inside these balls and estimates the omitted tail. It does not assert that the two-copy bound implies the indicator test for every centre.

## The estimates that connect these tests to a price

Write $T=\int |F_{\rm cap}|$, $Z=\int F_{\rm cap}$ and $L=\int |F|$. The required chart and return estimates on the specified history give $\int|F-F_{\rm cap}|\le e^{-4S}T$. They are used **before** the cap price is available.

**1.** The [previous unrestricted variation](../../Lean/Clover/ProbeRoute.lean) $M_-$ satisfies $M_-\le4e^{S/2}T$. Restrict the return estimate to the previous prefix. The real one-step estimate with its boundary error absorbed costs at most $2e^{S/2}$, and replacing the previous cap by the exact observation costs at most another factor of two.

**2.** Put $`E=\#\mathrm{links}`$, $\lambda=\beta E$, $w=\mathrm{normal}(\beta)^E$ and $\Delta_g f(V)=f(V)-f(Vg)$. For any ordered list of $j$ right shifts satisfying $`\|1-g_e\|_{\rm op}\le h`$ on every link, [the last exact push](../../Lean/Clover/ProbePush.lean) gives

```math
   \|\Delta_{g_1}\cdots\Delta_{g_j}F\|_\infty
      \le M_-\, e^2 w^{-1} j! ((\lambda+2)h)^j .
```

In the [kernel](../../Lean/Clover/ProbeKernel.lean) the real exponential is $e^{-\lambda} e^{\lambda\phi}$, divided by $w$. A [linear test on the matrix coefficients](../../Lean/Clover/ProbeField.lean) prices one right difference of the averaged trace $\phi$ by $h$. [Products](../../Lean/Clover/ProbeLetters.lean) add the charges. The powers $\phi^m$ have charge $mh$ and [iteration](../../Lean/Clover/ProbePowers.lean) costs $(mh)^j$. The [exponential sum](../../Lean/Clover/ProbeSeries.lean) uses $x^j\le j!e^x$ at $x=m/(\lambda+2)$. It retains the exact constant $e^{-\lambda}$.

**3.** Choose $j=\lceil S/2\rceil$ and $h=e^{-8}/((S+1)(\lambda+2))$. [The price](../../Lean/Clover/ProbeAllowance.lean) above is at most $e^{2-3S}M_-$. For a finite positive measure on these shifts whose two-sided translates average $F$ to at most $K$ after division by its mass, [successive subtraction](../../Lean/Clover/ProbeRecover.lean) gives

```math
        L \le (2^j-1)K + e^{2-3S}M_- .
```

A right difference doubles the average bound. The shifts need not commute.

**4.** For the indicator test use Haar on the link balls. For the two-copy test multiply it by the displayed polynomial in the relative links. In either case the mass is at least $e^{-S/8}$. Off the balls the [polynomial is at most](../../Lean/Clover/ReplicaOutside.lean) $e^{-8S}$. [Inside](../../Lean/Clover/ReplicaInside.lean), the smaller balls of defect at most $N^{-2}$ each retain a factor of at least $1/2$. These statements hold with the conditions of [Ready](../../Lean/Clover/ProbeMeasurement.lean) and [Equipped](../../Lean/Clover/ReplicaGrid.lean). Both sets of mesh conditions hold at all sufficiently large eligible levels for fixed $D,\theta,\sigma>0$ uniformly on the shapes with at most 648 faces in the shape label. The [auxiliary logarithmic cost](../../Lean/Clover/ProbeOverhead.lean) divided by $(\log k)^4$ tends to $36v_R(D/\theta)^3$. This is the limit for the chosen upper bound on cost. The two-copy proof uses additional slack for its smaller inner balls.

**5.** In the first case take $`K=e^{S/4}|Z_*|`$. In the second take $`K=e^{S/4}(|Z_*|+e^{-8S}L)`$ by [truncation](../../Lean/Clover/ReplicaTruncate.lean). [Absorption](../../Lean/Clover/ProbeTrade.lean) gives $T\le e^S |Z|$ for the indicator version. The [extra term](../../Lean/Clover/ReplicaRecover.lean) for the polynomial is absorbed using $L\le(1+e^{-4S})T$. This gives $T\le e^{2S}|Z|$. In both cases $Z\ne0$ follows from the comparison and $Z_*\ne0$.

## Scope in the physical criterion

The [indicator route](../../Lean/Clover/ProbeRecord.lean) and [two-copy route](../../Lean/Clover/ReplicaRecord.lean) apply to positive-depth recorded histories with the stated return data. [The selected charts](../../Lean/Clover/ReplicaCharts.lean) supply that return when the chart, source, phase and setup hypotheses hold. In [ReplicaLate](../../Lean/Clover/ReplicaAfter.lean) the other requirements still include the tracked history, the remaining rows beyond any fixed initial segment, the last correction, the count ceiling and the [accurate deficit](PRECISION.md) on the same arbitrarily fine meshes. The [final theorem](../../Lean/Clover/ReplicaCriterion.lean) gives a construction under those conditions. A visible trial on that construction is additionally required for a physical gap.

Microscopic link-product bounds do not immediately bound the displayed pairing after the pushes. The [prediction](../../Lean/Regulator/TorusCells.lean) combines paths in adjacent cells, with a [normalization and fallback](../../Lean/Regulator/LinkVariation.lean). In particular conditioning one copy and bounding its inner integral leaves the variation of the second copy. An estimate using only that argument loses a factor that the test is meant to control.
