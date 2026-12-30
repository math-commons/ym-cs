# Clover estimates on signed histories

[The latest criterion](SCALAR.md) uses degree proportional to the terminal coupling. It reduces the required variation price to a signed circuit estimate or a sum of conditional marginal estimates, retaining the separate history and finite-size hypotheses.

The new proofs extend the frozen [large-level development](../finite-level/SHELL-COMPARISON.md). They concern three-dimensional Yang–Mills–Chern–Simons at finite integral level. The physical gap and the infinite-volume construction at a selected level remain open.

[Precision of the five-box test](PRECISION.md) gives a strengthened criterion and varying-aspect alternative. The original face limit remains in force for the signed return used on the small boxes.

## What was proved on the actual laws

[Serial.uniform_charts](../../Lean/Clover/SerialRun.lean) supplies a plan for each sufficiently large odd dilation $\ell$. Fix any finite $j$ and any positive outer link radius. One can choose positive chart, cutoff and decay parameters and a cost $J$ **before** choosing $k\ge1$. For each such $k$ and each positive lower floor on terminal coupling, at all sufficiently large starting depths $n$ and for every sufficiently tall terminal box there is a recorded, tracked physical history. At every $0\le i\le j$ the law on that same history has the real correction against the candidate at $i$ and the signed phase rows. It satisfies the frozen [ChartsAt](../../Lean/FiniteLevel/LevelChartsHistory.lean) test for each prefix ending there, including its last real correction.

[Serial.initial_segment](../../Lean/Clover/SerialPrefix.lean) proves more about the choices. On **any** recorded history with tracked links through the specified segment and the stated smallness conditions, the row estimates at an index hold for every valid pure route there. A tracked link carries its incoming pure route. A bare passage alone does not store this information. [Serial.Priced.at_link](../../Lean/Clover/SerialRead.lean) makes the result apply to any aligned tracked link at those indices.

The quantifier order matters. The bounds depend on $j$. They do not cover an entire history with constants fixed as $n\to\infty$. In particular the theorem cannot be applied with $j=n$ inside the continuum criterion. The fluctuation cutoff at a fixed step is allowed to shrink with $k$. The mesh proof uses growth of the coupling $\ell^{n-i}\beta$ as $n$ grows at fixed $i$.

### How the induction works

1. The [mixed expansion](../../Lean/Clover/MixedPowers.lean) keeps the weights of the two types of vertices separate. A vertex carrying $\epsilon^p$ has high degree $p+2$ for the pure part and $p$ for a light term. The latter can be charged a smaller price in the absolute convergence proof. [The tuning](../../Lean/Clover/MixedTuning.lean) gives a positive upper cap on the physical cutoff independent of $k$. The Taylor and deletion bounds are applied to the original integrand. [The series theorem](../../Lean/Clover/MixedIntegral.lean) and [transfer](../../Lean/Clover/MixedEarn.lean) retain the actual normalization of the signed, empty and paired laws.
2. [The Wilson Gram residual](../../Lean/Clover/GramOperator.lean) uses $X=1-D^\dagger D/25$. [Decay of powers](../../Lean/Clover/GramPowers.lean) permits summing $-\sum_{m\ge1}\mathrm{tr}_x\ X^m/m$ by site. The diagonal traces are [invariant under frame changes](../../Lean/Clover/GramCovariant.lean) on the real chart. [The determinant identity](../../Lean/Clover/GramModulus.lean) retains the scalar $5^{4kV}$ for $V$ sites and the factor $k/2$ in the real log. A separate [signed and real representation](../../Lean/Clover/GramOrigin.lean) avoids choosing a new global branch for the phase.
3. [Stationary transfer](../../Lean/Clover/GramTransfer.lean) groups fine anchors into their coarse cells. The [frame bound](../../Lean/Clover/GramFrames.lean) multiplies the incoming error by $\ell^3$, so the initial exactly invariant part is free. [The remaining charges](../../Lean/Clover/GramAdvance.lean) bound the real frame error independently of $k$ and the analytic cost by $Jk$. [The first application](../../Lean/Clover/GramPhysical.lean) gives the physical row estimates after the actual trim. The frame estimate holds on the larger series ball while the density identity is required on the smaller tube.
4. [Action germs](../../Lean/Clover/GermSerial.lean) are independent of the route. [Local comparison](../../Lean/Clover/GermFiber.lean) at a stationary center transfers the second variation and hence the cut. [The analytic continuation](../../Lean/Clover/GermWindow.lean) allows the next step to use the representative whose logarithmic series has just been established. [OnTube.step](../../Lean/Clover/SerialPackage.lean) uses the backward bound at index zero to preserve equality with an auxiliary untrimmed law for all three components. This step leaves the chosen recorded history unchanged.
5. [Serial.transit](../../Lean/Clover/SerialStep.lean) combines these estimates for one compatible input. [The induction](../../Lean/Clover/SerialInduct.lean) takes the smaller radii and rates, the larger costs and the smaller mesh allowances over the fixed segment. [The mesh calculation](../../Lean/Clover/SerialMesh.lean) discharges all the fluctuation inequalities on that segment. [Shells.after_segment](../../Lean/Clover/SerialCriterion.lean) uses this result in the earlier one-sided shell criterion.

## The volume cost of the terminal integral

Write $T_R$ for the capped integral of the modulus, $Z_R$ for the complex cap trace and $a_R$ for the modulus of the density at the vacuum. Let $H=2\lceil D\log(k)/(2\theta)\rceil$ and $v_R$ be the volume of the shape label. On the final grid $V_R=H^3v_R$. These quantities use the original product Haar probability. There is no division by the probability of the cap.

For a valid last chart with the thermal rates in [sharp](../../Lean/Clover/HaarSharp.lean), every fixed $\epsilon>0$ and all sufficiently large eligible levels, the following holds for the target shape, uniformly in the history depth.

$$
  0<a_R,\qquad
  e^{-(p_R+\epsilon)(\log k)^4}
  \le T_R/a_R\le
  e^{-(p_R-\epsilon)(\log k)^4},\qquad
  p_R=3v_R(D/\theta)^3 .
$$

The explicit hypotheses include a valid choice, the comparison rates and radius conditions, a sufficiently narrow thermal band, $8\theta\le Dt$, admission, the final mesh and the last chart. [The lower bound](../../Lean/Clover/HaarTerminalGrid.lean) uses fewer assumptions. The [finite tree bounds](../../Lean/Clover/HaarMass.lean) use $2V_R+1$ free links for the lower integral and $2V_R-2$ pivot plaquettes for the upper integral. Both have cost $3\log\sqrt{\beta_0}$ per factor up to a bounded term. [The height limit](../../Lean/Clover/HaarHeight.lean), [coupling limit](../../Lean/Clover/HaarLog.lean) and [two prices](../../Lean/Clover/HaarDensity.lean) justify the coefficient including the rounding of $H$.

For $B=222$, $p_B=24(D/\theta)^3$. [The threshold and phase bounds](../../Lean/Clover/HaarPhase.lean) confirm the coefficient under these hypotheses. A bound $|Z_B|\ge a_B e^{-E(\log k)^4}$ along arbitrarily large eligible levels needs $E\ge p_B$. An additional bound $|Z_B|\ge T_B e^{-F(\log k)^4}$ suffices with $E=p_B+\epsilon+F$. The Haar calculation itself says nothing about cancellation inside $T_B$.

## An alternative based entirely on terminal sizes

[Charts.terminal](../../Lean/Clover/HaarCriterion.lean) supplies a second conditional implication. The [test](../../Lean/Clover/HaarAfter.lean) uses one fixed initial segment as above. Its early requirement is just the tracked links through the next input. It asks for the remaining charts, the accurate count and deficit tests on common meshes, and [one of two terminal bounds](../../Lean/Clover/HaarEndData.lean). Write $S=\sigma\beta_0$.

* One option is $T_R\le e^{2S}|Z_R|$ with $Z_R\ne0$ on each required shape.
* The other option uses $|Z_B|>0$, $T_B\le e^S|Z_B|$, and the following single weighted inequality on the other positive integrals.

$$
             \sum_{R\ne B}w_R \log T_R \le m\log |Z_B| + S .
$$

| Family | Shapes in order | Weights | $m$ |
| --- | --- | --- | --- |
| Five | 111, 113, 133, 333 | 1, 3, 3, 1 | 8 |
| Eight | 111, 411, 431, 433, 211, 231, 233 | 8, 7, 4, 1, 1, 12, 7 | 40 |

[Weighted](../../Lean/Clover/HaarBalance.lean) expresses the second test using the five-box deficit or the eight-box cover cost. The total weights and volume-weighted sums cancel the intercept and the volume slope. The eight-box **accurate** test continues to use the original eight-box cost.

To see the comparison, the recorded return estimate first bounds the error between $Z_R$ and the exact uncut trace by $e^{-4S}T_R$. Thus the uncut log modulus is at most $\log T_R+1$. The central uncut log modulus is at least $\log|Z_B|-1$. Reflection positivity of the exact traces gives the lower estimate for the weighted sum of the uncut logs. Isolating any one term costs at most $S+15$ in the five-box case and $S+79$ in the eight-box case. [The margin proof](../../Lean/Clover/HaarMargin.lean) converts this into the first option when $S\ge80$. [Recovery](../../Lean/Clover/HaarRecover.lean) and [the trial implication](../../Lean/Clover/HaarEndTrial.lean) then use the actual capped logs. No reflection positivity of the capped variation is assumed.

This avoids an affine pressure estimate or a bound on every shell as a prerequisite. It does not establish either terminal bound. In this version the accurate tests include the count ceiling and the tolerance $2^{-131}(2k+1)^{-9}$ on the specified deficit. The conditional conclusion is the clover construction at a selected finite level. The positive gap further needs visibility of the clover trial in the same construction.


## A uniform estimate for the vacuum on every interval

[Still.uniform](../../Lean/Clover/StillUniform.lean) strengthens [Drift.uniform](../../Lean/FiniteLevel/LevelDriftUniform.lean). Given $\eta>0$ and admissible incoming analytic parameters, choose the physical cutoff small enough and then a sufficiently narrow thermal band. For each eligible grid, at **every depth** on a recorded history with the required incoming rows, the same actual sequence of positive normalization factors $f_i$ works on all intervals $0\le j\le m\le n$. For $a_i$ the magnitude at the identity and $V_i$ the number of sites,

```math
 \left|\log a_m-\log a_j-\sum_{i=j}^{m-1}\log f_i\right|\le \eta(V_j-V_m).
```

The statement uses the original high-mode determinants in $f_i$ and the actual vacuum values. In the zero-length case the error is identically zero. At positive depth the link estimates also give nonvanishing at each recorded vacuum.

The new point is the absence of the old $48\delta^2 D^2 k^2/(\ell\beta_i)$ term **at the vacuum**. For every individual real high coordinate, a constant half-turn in colour space reverses that coordinate. The stationary relative density is exactly even along this line by [covariance and gauge invariance](../../Lean/Clover/StillSpin.lean). Its [first derivative](../../Lean/Clover/StillRay.lean) is obtained by differentiating the total exponent, including the masked local terms. Since the exponential never vanishes, [evenness](../../Lean/Clover/StillEven.lean) sets each component of the total source to zero. No global branch choice enters. The original shifted estimate can now be used with zero source bound, at [cost](../../Lean/Clover/StillLink.lean) $2\xi$ per free mode. [The seed](../../Lean/Clover/StillSeed.lean) uses the same linear $k/\beta$ condition as later steps, and [the costs telescope](../../Lean/Clover/StillIntervals.lean) to $6\xi(V_j-V_m)$.

The fixed cost per site still remains, as does the dependence of the determinant on the periods. The result alone cannot give a summable comparison between different shapes.

## Improved precision

[Charts.relaxed](../../Lean/Clover/ShortCriterion.lean) raises the five- and eight-shape cap tolerance to $2^{-109}(2k+1)^{-9}$ with the same accuracy estimate on the return error. [The separate proof and examples](PRECISION.md) also cover the uncut test with the original count and a new variable-length test. The tolerance has been enlarged, but the interacting readings have not been bounded by it.
