# One extra time period at rank two

[Equivalence](../../Lean/Observables/TwoReadFirst.lean) · [Time-first theorem](../../Lean/Observables/TwoReadOrder.lean) · [Choosing the time](../../Lean/Observables/TwoReadLate.lean) · [Thermal expansion](MARKED-TRACE.md) · [Order of limits](ORDER.md) · [Build](../BUILD.md)

**Proved in Lean, 25 December 2026.** Assume the scalar estimate at thermal rank at most two. For each separated clover product, taking time to infinity first gives the plane value exactly when every simultaneous limit with sufficiently long time period gives that value. At rank two, a single extra comparison per spatial base suffices to test this. The time can be selected from the unmarked partition function alone.

The finite time test works at every thermal rank under the scalar hypothesis. At most $r-1$ extra periods per spatial base suffice at rank ceiling $r$. The choice uses the unmarked heat list and works for all fixed products.

## Which limits agree?

Take the fixed-torus continuum limit first. Use unit coupling, nonnegative integer level and reference length one. Fix a product $P$ at distinct points and a spatial exhaustion $X_i,Y_i\in[L_i,M L_i]$, where $L_i=2n_i$, $n_i$ are integers tending to infinity and $M$ is fixed. The [Grows](../../Lean/Observables/LongPaths.lean) formulation allows any filter. Write $C_i(T)$ for the continuum torus expectation, $c_i$ for its infinite-time [cylinder limit](CYLINDER.md) and $p$ for the [plane value](INFINITE-CLOVERS.md) on comparable boxes.

Under $\texttt{ThermalBound.Scalar}\ l\ 2$, the following are equivalent for this word along this exhaustion.

1. $c_i\to p$.
2. For every $\varepsilon>0$, eventually $|C_i(T)-p|\le\varepsilon$ for **all** $T\ge L_i$.
3. $C_i(T_i)\to p$ for every choice of real $T_i\ge L_i$ eventually.

See [Grows.order_two](../../Lean/Observables/TwoReadOrder.lean) and [Grows.all_iff](../../Lean/Observables/TwoReadFirst.lean). When the actual thermal rank is one, all three conclusions already hold. The statement at rank two needs no assumption of plane vacuum uniqueness or exact degeneracy.

## How to check the rank-two case

Assume the quantitative scalar estimate at rank exactly two. At each base form the effective count from the two full signed continuum traces

$$
 D_i(t)=Z_i(t)^2/Z_i(2t).
$$

Start at $L_i$. Use the first period $V_i=2^k L_i$, $k\ge0$, at which $D_i(V_i)\le3/2$. If there is no such period, set $V_i=L_i$. Then the three statements above are also equivalent to

$$
 C_i(V_i)-C_i(L_i)\longrightarrow0 .
$$

This is [Grows.first_iff](../../Lean/Observables/TwoReadFirst.lean). The same selected times work for all fixed products. The difference requires no prior knowledge of $p$. Any later time that meets the threshold also works by [Grows.probe_time](../../Lean/Observables/TwoReadOrder.lean) and [Grows.difference_iff](../../Lean/Observables/TwoReadFirst.lean).

**Cost and limits of the test.** There is at most one extra marked reading per base per product. There is no bound on the number of unmarked doublings. The no-crossing branch is a mathematical convention. If the first two heat weights agree, the count is always at least two. If they differ, the count tends to one and a crossing occurs. A finite unsuccessful search cannot certify the first case. The test concerns continuum expectations and does not assume a count comparison exactly at the threshold persists on finite meshes.

## Why the two values suffice

Suppress $i$. Let $q_j=w_j/w_0$ be the normalized heat weights, $q=q_1$ and $M(t)=\sum_j q_j^t$. By [TwoReadWeight](../../Lean/Observables/TwoReadWeight.lean) the scalar estimate eventually gives $M(L)\le3$, $q^L\ge3/4$, and a bound $\delta\to0$ on $\sum_{j\ge2} q_j^L$. The latter tail decreases as time grows.

Choose a shorter time $R=2\lfloor n/2\rfloor$. The reflected norm and $M(R)$ are [uniformly bounded](../../Lean/Observables/TwoReadFit.lean) because the shorter box is still comparable. Translate the product into positive time. Truncating its [thermal expansion](MARKED-TRACE.md) after two entries yields complex numbers $A,B$ depending on the spatial base and the word such that

$$
 \left|M(T)(C(T)-p)-(A+B q^T)\right|
 \le E=\sqrt{H\delta}+\delta|p|\qquad(T\ge L).
$$

Here $H$ is one bound on the product of the reflected norm at $R$ and $M(R)$. The [affine approximation](../../Lean/Observables/TwoReadModel.lean) uses $2T-R\ge L$. It stays accurate throughout the transition between the two weights, however late it occurs.

If the weights agree then the line is evaluated at just one point. Otherwise $1+q^V\le M(V)\le D(V)\le3/2$. Thus $q^V\le1/2$, separated by at least $1/4$ from $q^L$. If both measured values are within $\eta$ of $p$, the line has modulus at most $E+3\eta$ at the two points. Its slope has modulus at most $8(E+3\eta)$, so the [bound on the full interval](../../Lean/Observables/TwoReadEstimate.lean) gives

$$
 |C(T)-p|\le E+9(E+3\eta)\qquad (T\ge L).
$$

Conversely, if the cylinder values converge to $p$, [every sufficiently late time is admissible](../../Lean/Observables/TwoReadLate.lean) at each base. Take one sufficiently late reading near the cylinder value. The uniform estimate then applies back to $L$.

This proves equivalence. It leaves open whether the interacting theory satisfies the scalar estimate or the extra comparison.
