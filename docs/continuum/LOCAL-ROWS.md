# A one-step test for the six clover products

[Fixed-torus construction](../../Lean/Observables/FixedTorusConstruction.lean) · [Local hypotheses](../../Lean/Observables/LocalGauge.lean) · [Proof of both estimates](FIXED-TORUS.md)

The nonlinear estimate can be proved using only one step at a time. The [construction](FIXED-TORUS.md) supplies both hypotheses of [`clover_from_germs`](../../Lean/Observables/CellGermLimit.lean). Both concern one branch of the actual Wilson history. The theorem concludes [`FixedTorusLimit`](../../Lean/Regulator/TorusLimit.lean) at every integer level, for every positive coupling and reference length. It includes every fixed number of insertions at distinct limiting points on moving rectangular tori. It concerns the fixed-volume theory.

## The two local estimates

Fix the positive variance parameter $\tau$. Use a sufficiently large odd integer $l$ as the blocking factor. Write $A$ for the derivative at identity of the stationary lift, in tree gauge. Its input is a real three-color link field on the coarse grid. The output is on the $l$-fold refinement. Write $d$ for the ordinary plaquette curl on either grid and $\Delta_u$ for translation by one in direction $u$ minus identity. Let $y$ be the parent of a fine site $x$.

**1.** [`UniformLinks`](../../Lean/Observables/CellLinkLimit.lean) asks for a common $Z\ge0$ independent of $l$. For each $l$ one may choose a positive rate $\mu$ and a finite bound $H$ depending on $l$. For every admissible input history and every branch, choose a site potential $P$ zero at the corners, and set $S_e=A_e+P_x-P_{x+\hat i}$ for a fine edge $e=(x,i)$. Each row of $S$ must have weighted absolute sum at most $Z/l$ with rate $\mu$, measuring distances from $x$ to input corners in coarse units. Supply the first identity below on all real input fields $v$, separately for each color component. The second is a [proved theorem](../../Lean/Observables/CellFaceBound.lean).

```math
\begin{aligned}
l(Sv)_i(x)&=\sum_z c_z v_z+\sum_f w_f(dv)_f,\\[0pt]
l^2(dAv)_{ij}(x)&=(dv)_{ij}(y)+\sum_{u,f}b_{uf}(\Delta_u dv)_f.
\end{aligned}
```

Here $z$ includes a link and color, and $f$ includes an oriented face and color. The row $c$ has **unweighted absolute sum at most one**. The weighted sums for $c,w$ together and for $b$ separately are bounded by $H$, using $`\exp(r\,\mathrm{dist}(y,\mathrm{base}))`$ for the setup rate $0<r\le\mu$. See [`LinkForm`](../../Lean/Observables/LocalLinks.lean) and [`FaceForm`](../../Lean/Observables/LocalFaces.lean).

**2.** [`UniformGerms`](../../Lean/Observables/CellGermLimit.lean) asks for power series giving that first variation. Their real evaluations must exponentiate to a gauge copy of the stationary center on **some neighborhood of zero**. Given $Z,\mu$ with $e^3Z+1\le l$ and the [proved uniform center estimate](../../Lean/Observables/CentreDisk.lean), allow all sufficiently small $r>0$, then all sufficiently small $t>0$ depending on $r$. For each branch of each Wilson history and every representative as above, choose series with zero constant term, derivative $S$ in normalized angles, and [absolute Taylor cost](../../Lean/Observables/StepTransfer.lean) at the parent at most $(e^3Z+1)/l$ per entry. The germ neighborhood may depend on the branch. The [continuation argument](../../Lean/Observables/CellOrbitGerm.lean) and [chart reconstruction](../../Lean/Observables/CellReadGerm.lean) then supply [`UniformCharts`](../../Lean/Observables/LocalLimit.lean).

[`full_interpolation`](../../Lean/Observables/CellLinkLimit.lean) combines the two identities by taking the lesser rate and larger bound. It supplies the older [`UniformInterpolation`](../../Lean/Observables/LocalLimit.lean) test. The coefficient of the parent face is exactly one. A depth-independent bound on the sum of all coefficients without this distinction could still multiply the leading term by a factor greater than one at each step. Both estimates use a **single gauge** for all coordinates. The two constants called $H$ in the real and complex tests may differ.

## From real identities to a complex matrix

[`scheduled_stage`](../../Lean/Observables/LadderPath.lean) reconstructs the history with fixed blocking factor $l$ from the Wilson initial data and the solved covariance at each recorded cut. [`ClassicalEdge.origin`](../../Lean/Observables/ClassArc.lean) keeps this evidence when extracting an individual step. A generic solved action could have used different factors. [`split_steps`](../../Lean/Observables/StepSchedule.lean) decomposes the stationary path and [`ScheduleAt.lift`](../../Lean/Observables/StepGauge.lean) composes chosen frames on its suffixes.

At each site use the following [scalar readings](../../Lean/Observables/StepAtoms.lean). Their derivatives are computed along each coordinate line of the input chart at identity.

| Reading | Scale multiplier $a_s$ | Allowed inputs in its row |
|---|---:|---|
| Normalized link angle | $l$ | Links, faces, differences |
| Projected plaquette | $l^2$ | Faces, differences |
| Forward difference of an untraced plaquette entry | $l^{5/2}$ | Differences |

Each [`TransferRow`](../../Lean/Observables/DirectSystem.lean) is a finite list of coefficients multiplying input readings. It agrees to first order with $a_s$ times the output reading after one stationary step. The weighted absolute sum is at most $H$. For inputs with the same scale multiplier as the output the unweighted absolute sum is at most one. The last two rows vanish on pure gauges.

The [projection](../../Lean/Observables/PatchProject.lean) differentiates to the ordinary real curl. [`link_ready`](../../Lean/Observables/LocalLinks.lean) implements the first identity above. [`face_ready`](../../Lean/Observables/LocalFaces.lean) implements the second, with cost at most $1+2H/t$ since recovering one real component uses two matrix entries. Here $t$ is fixed for the full history. [`delta_row`](../../Lean/Observables/FirstObserve.lean) supplies the last row with cost at most one for sufficiently large $l$. It uses the inverse cube estimate with no further transport hypothesis.

## Why the errors sum

Index visits backwards from the observation grid by $i$ and write $b_i=l^i$. Let $q$ be the one-step angle cost at the parent. [`Allow`](../../Lean/Observables/DirectLoss.lean) uses

```math
  e^{6r} ql\le G,\qquad 1\le G,\qquad 2G^5\le\sqrt l .
```

These choices are possible when $r\le1$ and $ql$ is bounded independently of $l$. The extra exponent accounts for changes of anchors. The [preliminary bound](../../Lean/Observables/DirectCeiling.lean) on the link series at visit $i$ is $\min(1,G^i/b_i)$.

Suppose all three types of readings have cost at most $C_i/a_s^i$, with $C_i\ge1$. Measure this cost in terminal units. For an input at distance $d$ in its own grid units, convexity gives

```math
 e^{rd/b_i}\le 1+b_i^{-1/2}e^{rd}.
```

An input of higher order also gains at least $b_i^{-1/2}$ from the scale multipliers. Thus [the linear contribution](../../Lean/Observables/DirectSystem.lean), after restoring the scale, costs at most $(1+H/\sqrt{b_i})C_i$.

Subtract that linear combination of **actual readings** from the scaled next reading. The resulting [error](../../Lean/Observables/DirectError.lean) has neither constant nor linear term. For the link the quadratic estimate is enough. For the two closed readings the error vanishes on pure gauges. [The Ward estimate](../../Lean/Observables/DirectWard.lean) is linear in the ordinary curl bound, which in turn follows from the projected face and the quadratic link error. [`TransferRow.error`](../../Lean/Observables/DirectBound.lean) bounds the closed contribution before restoring the scale by

```math
     K C_i G^{5i}/b_i^3.
```

The largest restoring multiplier is $b_i^{5/2}$, leaving a factor at most $2^{-i}$. The extra anchor change costs at most $\exp(3r/b_i)$. [One step](../../Lean/Observables/DirectNext.lean) and [the interval induction](../../Lean/Observables/DirectInterval.lean) give

```math
 C_{i+1}\le(1+K'2^{-i})C_i,\qquad C_i\le C_0\exp(2K').
```

This proves the powers $b_i^{-1}, b_i^{-2}, b_i^{-5/2}$ needed by the [clover comparison](PLAQUETTES.md). No summability assumption on the nonlinear errors is left in the test.

[`direct_construction`](../../Lean/Observables/DirectTest.lean) applies the estimates on two compatible grids. [`factors`](../../Lean/Observables/LocalTarget.lean) chooses $l$ and $2l+1$ above every threshold, and [`fixed_torus`](../../Lean/Observables/LocalLimit.lean) handles the radius choices and conclusion.

## Another sufficient test

[`linear_construction`](../../Lean/Observables/StepCriterion.lean) requires only $e^{6r}q<1$ in the analytic estimate. Its additional hypothesis is an [interval matrix estimate](../../Lean/Observables/StepMatrices.lean) matching derivatives on all intermediate grids, with powers $1,2,3$. It implies the earlier nonlinear criterion. The one-step argument above uses less than a full third power on the last reading and proves the interval estimates it needs directly.
