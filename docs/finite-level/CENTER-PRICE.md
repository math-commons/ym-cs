# One signed lower bound on the central cube

The small-link proof replaces the two-sided output bound with one-sided growth of the real log correction, using the correction chart through the final output.

[Final implication](../../Lean/FiniteLevel/LevelCenterJoint.lean)

The two shape tests use **one** lower bound for the signed terminal integral at shape $222$. The other terminal size estimates can be upper bounds at the identity field. This is a sufficient condition. We still need the local analytic and geometric estimates, the terminal estimates specified here, and the signed count and deficit bounds. The separate excitation test for a physical gap remains open.

## Precise inputs

Fix the constants and grid as in [budget_levels](../../Lean/FiniteLevel/LevelCenterBudget.lean). Write $S=\sigma\beta_0$, $H=E(\log k)^4$ with $E>0$ fixed after the period and coupling parameters and before the selected even level $k$. The height of the grid is a different number, denoted here by $N_0$. For sufficiently large selected levels

```math
   H\ge1,\qquad 80H\le S,\qquad 216 C N_0^3\le H/2.
```

Here $C$ is the constant in the two-sided log estimate of [LogTest](../../Lean/FiniteLevel/LevelTiltLocal.lean). The [fourth-power estimate](../../Lean/FiniteLevel/LevelCenterLog.lean) uses $N_0=O(\log k)$ and $\beta_0\ge k$.

For a fixed positive depth $n$ use either the five shapes or the eight shapes in the transfer test. Use the actual recorded laws with the local peak and phase conditions. Denote the terminal signed density before capping by $I_R$, the cap integral by $Z_R$, its capped variation by $T_R$, and the uncut microscopic trace by $\mathcal Z_R$. [CenterInput](../../Lean/FiniteLevel/LevelCenterInput.lean) asks for real numbers $L,b$ such that, with $`Q_R=L+b\,\mathrm{vol}(R)`$,

```math
     |I_R(1)|\le e^{Q_R+H/2}\quad\text{for all required }R,\qquad
     |Z_{222}|\ge e^{Q_{222}-H}.
```

The scalar and bulk coefficient may depend on the common mesh, but must be the same across shapes. In particular this test is in the original units of the records. One cannot rescale individual records independently without accounting for that change. The real log estimate on the final step gives the [bound at the vacuum](../../Lean/FiniteLevel/LevelCenterLast.lean)

```math
    T_R\le |I_R(1)|\,e^{216 C N_0^3}\le e^{Q_R+H}.
```

The [absolute comparison before normalization](../../Lean/FiniteLevel/LevelCenterReady.lean) gives $|\mathcal Z_R-Z_R|\le e^{-4S}T_R$. It follows that the residuals $g_R=\log|\mathcal Z_R|-Q_R$ are all at most $2H$ and $g_{222}\ge-2H$.

## Why the other signed lower bounds follow

The exact five-box deficit is nonnegative by midpoint convexity. It is unchanged on subtracting $Q$. Thus

```math
    8g_{222}\le g_{111}+3g_{113}+3g_{133}+g_{333}.
```

For the eight shapes a [plane midpoint inequality](../../Lean/FiniteLevel/LevelCenterPlane.lean) instead gives

```math
    4g_{222}\le g_{211}+2g_{231}+g_{233}.
```

The eight-shape cost on **uncut** traces dominates the five-box deficit. Add eight copies of the plane inequality to the nonnegative eight-shape cost. The result is

```math
   40g_{222}\le 8g_{111}+7g_{411}+4g_{431}+g_{433}
                    +g_{211}+12g_{231}+7g_{233}.
```

All coefficients on the right are positive, with sum 40. Holding all other terms at their upper bounds forces each residual to be at least $-79(2H)$ in the eight-shape case. The five-shape bound is $-15(2H)$. The proof uses symmetry and convexity of the exact traces only.

The [slack calculation](../../Lean/FiniteLevel/LevelCenterMargin.lean) then gives $|Z_R|\ge e^{Q_R-159H}>0$ and $T_R\le e^{2S}|Z_R|$ for every required shape. [Centered.checked](../../Lean/FiniteLevel/LevelCenterPay.lean) supplies the normalized comparison, including all earlier observation grids along each such record.

## What still needs high accuracy

The fourth-power allowance proves a **coarse bound on cancellation**. The capped log values $\log |Z_R|$ must still pass the much more accurate count and five- or eight-shape deficit test. [Joined.center](../../Lean/FiniteLevel/LevelCenterJoint.lean) uses these tests on arbitrarily fine common meshes at one selected level to give the infinite-volume clover construction and, with the trial signal, the gap. This implication does not prove the input estimates. Coherence of observation laws over different depths is also separate.
