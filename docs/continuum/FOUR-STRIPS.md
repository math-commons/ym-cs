# At most one stationary clover dimension per unit of thermal rank

Assume the scalar trace estimate at unit coupling, nonnegative integer level and reference one. Let $d$ be the positive integer in its leading large-box asymptotic and $r$ a supplied upper bound. Write $P$ for orthogonal projection onto all time-invariant vectors in the plane clover Hilbert space and $\Omega$ for the empty word.

[FourStrip.dimension and sharp_count](../../Lean/Observables/FourStripDimension.lean) give

$$
1\le\dim P\mathcal H\le d\le r.
$$

The earlier [two-sided slab argument](../../Lean/Observables/SlabRankDimension.lean) gives $d^2$. The improvement comes from crossing the order of two inserted strips and then taking their spatial separation to infinity. It requires neither a rank-one hypothesis nor an identification of the stationary vectors with mutually disjoint phases.

For any finite family of positive-time words $W_i$ put $G_{ij}=\langle P\phi W_j,P\phi W_i\rangle$, using the inner product linear in its second argument. The stronger [quadratic inequality](../../Lean/Observables/FourStripTrace.lean) is

$$
\boxed{\big(\mathrm{tr}(MGM^\ast)\big)^2
        \le d\ \Vert MGM^\ast\Vert_{\mathrm F}^2}
\qquad\text{for every complex square matrix } M.
$$

Take independent projected words spanning the stationary space, available by [density and finite dimensionality](../../Lean/Observables/InertiaBasis.lean). Use an orthonormal basis of their span to choose $M$ with $MGM^*=I_k$. This gives $k^2\le dk$, and the unit vector $\Omega$ gives $k\ge1$.

## The finite inequality

For matrix families $A_i,B_i,C_i,D_i$ write $R(A)_ {ij}=\mathrm{Tr}(A_j^\ast A_i)$ and $[F,H]=\mathrm{Re}\ \sum_{ij} F_{ij}\overline{H_{ij}}$. The [crossed estimate](../../Lean/Observables/CrossTraceInequality.lean) is

$$
2\ \mathrm{Re}\ \sum_{ij}\mathrm{Tr}\big((C_jB_i)^\ast A_iD_j\big)
 \le [R(A),R(B)]+[R(C),R(D)].
$$

Indeed take the four-index array $\sum_i A_i(a,b)\overline{B_i(d,c)}$ and the corresponding array for $C,D$ with $b,d$ exchanged. The left side is twice the real part of their inner product. The right side is the sum of the squared norms. This step is purely algebraic.

Use probes $X_i,Y_i$ of width $h=c/3$ between empty buffers $Q$ of width $b/3$ and $S$ of width $(v-c)/3$. Put $t=b+c$ and $a=t+v$. Set

$$
 A_i=S X_i,\quad B_i=X_i Q,\quad C_i=S Y_i,\quad D_i=Y_i Q.
$$

The two long strips have opposite orders, since the earliest factor stands on the right. Each has width $a/3$. On the lattice the [join](../../Lean/Observables/CrossTraceStrip.lean) counts the intervening seam once. The [signed estimate](../../Lean/Observables/CrossTraceSigned.lean) passes from the common positive transfer representation of the polynomial approximants to the original integrals. Linear combinations are taken before the estimate. [FourStripFixed](../../Lean/Observables/FourStripFixed.lean) uses common meshes for all the words, products and end readings, retaining the reflection signs.

With spatial periods $2a/3$, abbreviate by $Z_j$ the unmarked partition function at time period $2j/3$. Normalizing the left side by $Z_a$ and the two end factors on the right by $Z_v,Z_t$ leaves a factor $Z_v Z_t/Z_a$ on the right. Choose

$$
 a=9n+3,\qquad b=3n,\qquad t=3n+c,\qquad v=a-t.
$$

At fixed $c$, the bulk factors cancel exactly. The three shapes have bounded aspect ratios, so the [factor](../../Lean/Observables/FourStripPrice.lean) tends to $d$.

## Moving the insertions into the interior

For fixed words the end matrices tend to the plane Gram matrices $F$ and $H$ at the front and back of the strip. For $F$ use the original words, for $H$ move them by $-h$ before forming the reflected pair. A [periodic half-turn](../../Lean/Observables/FourStripTurn.lean) brings the latter readings back to fixed sites.

The long-strip insertions move with the size of the box. [Crossing.plateau](../../Lean/Observables/CrossingPlateau.lean) proves that in a cube of half-length $3n+1$ the reflected Gram entry for two fixed words advanced by integer heights $i(n),j(n)$ tends to their stationary Gram entry whenever both heights tend to infinity and are eventually at most $n$. This is where control beyond pointwise fixed-site convergence is needed.

In the [finite Gram representation](../../Lean/Observables/CrossingVectors.lean), the squared norm of a unit time increment is a difference of four readings. After exponential weighting its value is bounded at both ends of the interval from $0$ to $n$ by fixed-site convergence and the earlier late-time estimate. The [chord argument](../../Lean/Observables/CrossingChord.lean) bounds each unweighted increment in norm by $C e^{-\mu j}$. Summing the tail from any fixed height $s$ controls both moving words uniformly. At height $s$ take the plane limit, then send $s$ to infinity by the common gap. The crossed strips use $i(n)=j(n)=n$ in [the plane inequality](../../Lean/Observables/FourStripPlane.lean).

## Separating the two probes

Put a spatially translated copy of the family $W$ at distance $L$ in one probe and the original family in the other. Use the same change of rows $M$ in both. The end matrices stay unchanged. To evaluate the stationary crossed term, first replace the projection between the two words by $T(s)$ for integer $s$. The error is bounded by a constant times $e^{-\mu s}$ uniformly for all sufficiently large $L$. The required bound on the norms of the two products follows by grouping the reflected pairs by spatial location and applying spatial clustering. This gives the [interchange of limits](../../Lean/Observables/FourStripInterchange.lean).

Write $\tau$ for time translation, $\theta$ for time reflection of sites and $\sigma$ for the parity sign. At fixed $s$, form the stationary vectors

```math
 V_{\alpha\gamma}(s)=\sigma(W_\gamma)\,P\phi\!\left(
  \tau_h\left[(\tau_{h+s}W_\alpha)\cup\theta W_\gamma\right]\right).
```

All sites in each bracket become strictly positive in time after the outer translation. Their [empty-word coordinate](../../Lean/Observables/FourStripBilinear.lean) is $\langle\phi W_\gamma,T(h+s)\phi W_\alpha\rangle$. For ket indices $(\alpha,\beta)$ and bra indices $(\gamma,\delta)$ the [entry](../../Lean/Observables/FourStripCopies.lean) for large $L$ is $\langle V_{\delta\beta}(s),V_{\alpha\gamma}(s)\rangle$. Consequently the full weighted sum is the [squared norm](../../Lean/Observables/FourStripSquare.lean)

```math
 \left\|\sum_{i,\alpha,\gamma}M_{i\alpha}\overline{M_{i\gamma}}
                   V_{\alpha\gamma}(s)\right\|^2.
```

Keeping just the squared empty-word coordinate and taking $s\to\infty$ gives the [lower bound](../../Lean/Observables/FourStripLower.lean) $(\mathrm{tr}\ MGM^\ast)^2$. This proves the intermediate estimate with right side $`d[MFM^*,MHM^*]`$.

Finally advance every word by $n$ and take $c=6n$, so that $h=2n$. The stationary Gram matrix is unchanged. [Both end matrices](../../Lean/Observables/FourStripCentered.lean) converge to $G$, proving the displayed quadratic inequality. Each stage uses a separate limit. No uniform convergence over growing field lists or colliding insertion sites is used.

The result allows $k<d$. It does not establish a decomposition into pure phases, integer phase weights or the scalar estimate for the interacting action. For a gap test independent of the number of stationary vectors see one fixed displacement.
