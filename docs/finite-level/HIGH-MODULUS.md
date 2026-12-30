# The size of the signed high integral

[Angular input](LATER-ANGULAR.md) · [One transfer](../../Lean/FiniteLevel/LevelTariffAt.lean) · [All intervals](../../Lean/FiniteLevel/LevelDriftIntervals.lean) · [Uniform estimate](../../Lean/FiniteLevel/LevelDriftUniform.lean)

## What is controlled

Use a recorded history with dilation $\ell\ge2$, a selected action and kernel on each step, and the same incoming real correction and phase rows as in the [chart criterion](../../Lean/FiniteLevel/LevelChartsHistory.lean) for $0<i<n$. There is no terminal row requirement for this estimate. Let $a_i$ be the **actual signed density** in record $i$, evaluated at the identity field. Let $S_i>0$ be the stationary factor [at the same field](../../Lean/FiniteLevel/LevelDriftIdentity.lean). It includes the normalized kernel, Haar constants, Gaussian ball mass, scale and inverse square root of the Hessian determinant.

For any $\eta>0$, at sufficiently small fixed high cutoff $\delta$, then sufficiently small thermal parameter $\theta$, on every eligible grid and for all sufficiently large starting depths, [Drift.uniform](../../Lean/FiniteLevel/LevelDriftUniform.lean) proves simultaneously for all shapes and all $0\le m\le n$

```math
 \left|\log |a_m|-\log |a_0|-\sum_{i<m}\log S_i\right|
 \le \eta V_0 .
```

Here $V_i$ counts sites at step $i$. At positive depth all $a_i$ are nonzero. The depth threshold can depend on the grid including its level. The proof takes $\eta$ before $\delta$. It gives no convergence to zero at fixed cutoff. The letter $a_i$ here denotes a point value, distinct from both a signed trace and an integral of absolute values.

## Proportional loss on one link

With $t=(\beta/\ell)^{-1/2}$, $r=\delta/t$ let $N$ count the independent high triples. Choose $0<x\le1/2$ and use $x\epsilon$ in place of the [universal analytic budget](../../Lean/FiniteLevel/LevelSourceRadius.lean). At every small representative where the window is identified, the outgoing integral is exactly

```math
 a_{\rm out}(V)=S(V)\,a_{\rm in}(Y)\,\exp w,\qquad
 |\Re w|\le N\left(2x+\frac{48\delta^2 D^2 k^2}{\ell\beta}\right),
 \qquad |\Im w|\le \pi .
```

Here $Y$ is the physical center of $V$. The logarithm is selected pointwise. This last imaginary-part bound makes no statement about continuity of the branch. The constant $D$ is supplied by [the first transfer](../../Lean/FiniteLevel/LevelSlopeReady.lean) or [later transfers](../../Lean/FiniteLevel/LevelSlopeAll.lean), before choosing the level. The later transfers use the incoming rows against the selected action. The physical high integral is neither a Gaussian approximation nor a replacement of the signed density by its modulus.

* [The heavy part](../../Lean/FiniteLevel/LevelSlopeVertices.lean) has no degree-one coefficient. Only the determinant or incoming light rows and the Haar Jacobian pay for the initial gradient, at most $b=2(Dk/\beta)r$ in the mode supremum norm.
* At the complex stationary point $q$, [the contraction](../../Lean/FiniteLevel/LevelQuantityCenter.lean) gives $`\|q\|\le 2b`$. [Restoring the original exponent at zero](../../Lean/FiniteLevel/LevelQuantityEnergy.lean) bounds the constant cost by $`3N\|q\|^2`$. The identity $\beta t^2=\ell$ gives the second term above.
* For the remaining conditioned product, [the scaled deletion test](../../Lean/FiniteLevel/LevelTariffScaled.lean) sets its degree parameter to $\sqrt x$ and divides the row charges by $x$. The physical integrand stays fixed. The first term of the absolutely convergent logarithmic majorant bounds each ratio's distance from 1 by $x$. Thus [each deletion costs](../../Lean/FiniteLevel/LevelTariffNear.lean) at most $2x$ in either log-modulus direction. [Scaling both the stationary and cutoff bounds](../../Lean/FiniteLevel/LevelTariffResolve.lean) pays for the smaller row threshold including the Jacobian.
* [The exact contour identity](../../Lean/FiniteLevel/LevelQuantityTransfer.lean), [proportional estimate](../../Lean/FiniteLevel/LevelTariffControl.lean) and [physical factorization](../../Lean/FiniteLevel/LevelTariffWindow.lean) transfer this result back to the trimmed kernel on its chart.

## Summing in physical units

The identity field maps to itself. Use a common $D$ dominating both charges and set

```math
 U_i=3 V_i\left(2x+\frac{48\delta^2D^2 k^2}{\ell\beta_i}\right).
```

Each transfer has $V_i=\ell^3 V_{i+1}$, $N_i=2V_i+V_{i+1}$ and $\beta_i=\ell\beta_{i+1}$. The [one-step loss](../../Lean/FiniteLevel/LevelDriftBudget.lean) is at most $U_i-U_{i+1}$. The same sequence of stationary factors works on every subinterval, with total error bounded by the difference of the endpoint allowances. Take $x=\min(1/2,\eta/12)$ and use [growth of the initial coupling](../../Lean/FiniteLevel/LevelDriftAsymptotic.lean).

## Remaining precision

The [central price test](CENTER-PRICE.md) needs a common affine baseline across shapes with slack $O((\log k)^4)$ on arbitrarily fine meshes. The extensive allowance $\eta V_0$ is too large even for that test. The signed terminal lower bound, accurate shape and count estimates, and a visible trial excitation are separate. Establishing the required incoming rows over a whole history remains open.
