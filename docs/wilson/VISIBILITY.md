# The sharp Wilson square and its fixed momentum components

[`IntegerLevel.wilson_squares`](../../Lean/Signal/WSignedCubes.lean) gives one subsequence for the sharp square, all fixed spatial modes, continuous spatial tests and [pairs with separated spatial projections](SEPARATION.md). It applies at every integer level. For the chosen square, the sharp pair and one fixed nonzero mode carry a common positive amount of spectral weight at nonzero energy differences.

## The physical correlation

Use the [scale choices](SIGNAL.md) with $|k|$ in the determinant estimates. First choose a sufficiently small side fraction $\alpha>0$. Then fix a sufficiently small period $z>0$. On $N=10h\ell^n$ sites per direction take $\beta=N/z$ and side $\lfloor\alpha N\rfloor$. The physical lengths in this note are in units of $4/g_3^2$. The loop is thin and has positive limiting side $\alpha z$.

Write $W$ for half the trace in the fundamental representation. With time lag $u$ and spatial displacement $v$ in lattice units, set

$$
 K_N(u,v)=\frac{\langle W(v,u)W(0,0)\rangle}{\langle W\rangle^2}-1,\qquad
 C_{N,m}(u)=N^{-2}\sum_v e^{2\pi i m\cdot v/N}K_N(u,v).
$$

The [actual expectations](../../Lean/Signal/WSignedConjugate.lean) use the full determinant. The single-loop means are nonzero at sufficiently fine resolution. Reversing the level conjugates the pair since the fundamental SU(2) trace is real. Thus the [Fourier coefficient](../../Lean/Signal/WSignedCharacter.lean) at $(-k,-m)$ is the conjugate of the one at $(k,m)$. At $v=0$ and equal sides the pair is real and independent of the sign of $k$.

Every subsequence admits a [further subsequence](../../Lean/Signal/WSignedJoint.lean) on which, for all $u/N\to t\in(0,1)$,

$$
 1+K_N(u,0)\to G(t),\qquad C_{N,m}(u)\to C_m(t).
$$

The label $s_p=10\alpha$ represents the chosen side. Countably many other admissible side labels can be included. The time lag and the lattice approximation to it can vary. [`PairLimit`](../../Lean/Signal/WSignedPhysical.lean) spells out the convergence for the detected mode directly in terms of the finite readings. A fixed $m$ means physical momentum $2\pi m/z$, independent of $N$.

## The spectral comparison

The sharp law $\mu$ and each mode law $\nu_m$ are positive finite measures determined by their respective correlations on the open time interval. With $|s|<1/2$,

```math
 G(1/2+s)-1=\int e^{sE}\,d\mu(E),\qquad
 C_m(1/2+s)=\int e^{sE}\,d\nu_m(E).
```

[`SpectralOrder.dominate`](../../Lean/Signal/WSignedDomination.lean) proves the following inequality on every Borel set $B$,

$$
 \sum_{m\in\mathbb Z^2}\nu_m(B)\le\mu(B).
$$

This is stronger than comparing correlation values at each time. The proof avoids an exchange of the continuum limit and the full finite-lattice Fourier sum.

1. At finite $N$ the temporal matrix of each character coefficient at lags $u_i+u_j$ is positive semidefinite by reflection positivity. Fourier inversion at zero spatial displacement sums these matrices to the point matrix. Deleting any set of characters leaves a [positive semidefinite complement](../../Lean/Signal/WSignedComplement.lean).
2. Fix a finite $S\subset\mathbb Z^2$. Its elements restrict to [distinct lattice characters](../../Lean/Signal/WSignedDistinct.lean) for all sufficiently large $N$. Otherwise two distinct continuous waves would agree on every point of the limiting torus. Passing to the joint limit gives [reflection positivity](../../Lean/Signal/WSignedRemainder.lean) of $G-1-\sum_{m\in S}C_m$.
3. [Bilateral Laplace reconstruction](../../Lean/Wilson/WilsonArrayLaplace.lean) gives a positive remainder law $\rho_S$. Uniqueness gives $\mu=\rho_S+\sum_{m\in S}\nu_m$. Taking the supremum over finite sets gives the inequality.

The [detected mode](SIGNAL-ENERGY.md) satisfies $\nu_m((-w,-r))\ge\varepsilon$ for some $0<r<w$ and $\varepsilon>0$. Since $G(t)=G(1-t)$, uniqueness also makes $\mu$ invariant under $E\mapsto-E$. Thus [both intervals](../../Lean/Signal/WSignedBands.lean) carry at least $\varepsilon$ for the sharp square. The bounds, the finite list of candidate indices and the early time interval are chosen before extraction. The [quantifiers](../../Lean/Signal/WSignedSpectrum.lean) allow the winning index to depend on the joint limit. The constants can depend on the physical setup.

In particular $G(t)>1$ for $0<t<1$ and $G$ increases strictly with $|t-1/2|$. Integrating the even derivatives against either detected interval gives a strictly positive lower bound, including at the midpoint. The energy variable is a signed thermal difference multiplied by the period. Additional weight can lie arbitrarily close to zero. A volume-independent vacuum gap remains open.

## A direct check without comparing measures

The strict time dependence also follows from an inequality using just two reflected dates. For a lattice character $\chi$, let $A=C_{N,\chi}(u)$, $B=C_{N,\chi}(N/2)$ and $D=C_{N,\chi}(N-u)$. Both reflection parities are available, so odd $u$ is allowed. The two-by-two matrix with diagonal $A,D$ and off-diagonal $B$ is positive semidefinite. Testing $(1-\lambda,-1)$ gives

$$
 2\lambda(A-B)-\lambda^2 A\le A+D-2B.
$$

Every right-hand side is nonnegative. [Summing over characters](../../Lean/Signal/WSignedExcess.lean) gives $2(K_N(u,0)-K_N(N/2,0))$. Keep just the detected character on the left and pass to the [joint limit](../../Lean/Signal/WSignedSharp.lean). If $g=C_m(t)-C_m(1/2)>0$, take $\lambda=g/C_m(t)$ to obtain

$$
 G(t)-G(1/2)\ge \frac{g^2}{2C_m(t)}>0 .
$$

The [thermal representation](../../Lean/Signal/WSignedThermal.lean) now implies strict variation on both halves of the circle. For any fixed pair of interior times at different distances from the midpoint, the ordered difference has a [positive lower bound before extraction](../../Lean/Signal/WSignedUniform.lean) on all sufficiently fine lattices. Otherwise a subsequence with differences tending to zero or below would have a further limit contradicting strict variation. The same argument applies to $G-1$ at any fixed interior time.

The [spatial decomposition](DECOMPOSITION.md) identifies the remaining thermal measure with escaped Fourier power. Its size, uniqueness of the profiles and absolute single-loop normalization remain open.
