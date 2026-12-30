# A terminal flat-field argument for larger squares

**Paper argument, pending independent review.** This appendix proposes an extension to the [checked small-square results](WILSON.md). The 311 Lean modules in the proof library do not prove the extension. The proof uses only the germ of each minimizing branch and continues the final marked word.

Fix a common setup as in [WilsonJoint](../../Lean/Wilson/WilsonJoint.lean), with $\tau>0$, a sufficiently large odd dilation $\ell$ and integer level $k$. Use the same bounded-aspect quantifiers on $M$ as [WilsonPeriod](../../Lean/Wilson/WilsonPeriod.lean). Allow its minimum side to be increased, then hold $M$ fixed. Write $N_i=M_i\ell^n$ and $\beta_0=\beta\ell^n$. For every $\varepsilon>0$ and $0<\theta<1$, the proposed conclusion is

```math
 \big|e^{\lambda_C}\langle W_C\rangle_{\beta_0,k}-1\big|\le\varepsilon
```

for sufficiently large $\beta$, all positive depths $n$ beyond the setup threshold, all basepoints and **every** planar coordinate square $C$ of side $0<a\le\frac12\min(N_i,N_j)$ in its plane. The charge $\lambda_C$ is taken from the same common history as the uncut comparison. The claim concerns the original uncut expectation, with no change to its action.

## 1. The zero set of the solved action

A field is flat if every elementary plaquette is the identity. A path on a flat field depends only on its initial site and its displacement in the integer cover. Indeed a swap of two consecutive steps on distinct axes is an elementary plaquette identity, also for negative steps after translating and inverting the identity. Opposite steps on one axis cancel. Sorting and cancelling therefore identifies any two such paths. Winding numbers are retained.

For a blocking step, define $D(V)$ on fine positive links by taking the identity inside each cell and $V_i(y)$ on every crossing link exiting cell $y$ in direction $i$. The [cell tree](../../Lean/Regulator/TorusCells.lean) takes only the within-cell positive remainders from its corner. Thus $D(V)$ is [on the tree](../../Lean/Regulator/CompactTree.lean) for every $V$. If $V$ is flat, so is $D(V)$, since a fine plaquette projects after deletion of within-cell steps to a constant path, a backtrack or a coarse plaquette. Straight corner transport is exactly $V$.

For any flat fine field, all paths averaged by [the predictor](../../Lean/Regulator/TorusCells.lean) have the same integer displacement $\ell e_i$, including the straight fallback. Their common $SU(2)$ value is fixed by [normalization](../../Lean/Regulator/LinkVariation.lean). The predicted field is therefore the corner transport, itself flat. In particular prediction of $D(V)$ is $V$ for flat $V$.

For any [Solved](../../Lean/Regulator/AnalyticTower.lean) action $A$ the following hold together.

1. $A\ge0$ globally, and $A(U)=0$ implies flatness.
2. If $U(s)$ is a curve through the identity field, differentiable there entrywise and flat near $s=0$, then $A(U(s))=0$ near zero.

Both hold at the initial positive multiple of [Wilson energy](../../Lean/Regulator/TorusRegulator.lean). Each defect $1-\Re\ \mathrm{tr}(g)/2$ is nonnegative and vanishes exactly at $g=1$. At a step with incoming coupling $\gamma>0$, the new action is [the charge](../../Lean/Regulator/MismatchVariation.lean)

```math
 A'(V)=A(B(V))+\frac{\gamma}{\ell\tau}
  \sum_e\mathrm{defect}\big(V_e\,\mathrm{predict}(B(V))_e^{-1}\big),
```

where $B$ denotes the [center](../../Lean/Regulator/StationaryHessian.lean). Nonnegativity is immediate. Equality forces $B(V)$ flat and $V$ its prediction, hence flat. Along a flat curve $V(s)$ as in item 2, $D(V(s))$ is an admissible curve, differentiable at zero and on the tree everywhere. By induction its charge is zero near zero. The branch comparison along these two curves implies $A'(V(s))\le0$ there. This proves both assertions. It also proves that the center of **any** branch with that solved input and positive charge coefficient is flat near zero along such curves, whether or not its output is another solved action. This last step needs only the comparison along the specified curves.

## 2. A flat terminal point and the whole stationary word

Use the [observed plan](../../Lean/Wilson/WilsonObservation.lean) from that history. At each step [the channel](../../Lean/FiniteLevel/LoopMarkedPlan.lean) has a built stage, so [Inputs.solved](../../Lean/Regulator/BranchStages.lean) supplies the solved action at its input. The [move](../../Lean/Regulator/PhysicalMove.lean) supplies [equality of the two centers near the identity](../../Lean/Regulator/UnchangedCore.lean). Thus the actual branch used in [the stationary field](../../Lean/FiniteLevel/LoopMarkedStationaryRead.lean) also takes identity-based flat curves to curves flat near zero. Its site rotation preserves flatness.

Here are details about the differentiability needed to iterate this claim. Start with a differentiable terminal angular curve $v(s)$ through $0$, flat after applying the chart map $\mathrm{expPoint}_t$. At a step, [the stationary read](../../Lean/FiniteLevel/LoopMarkedMatrixStation.lean) decodes the incoming angles exactly. The branch passes through $1$ and is differentiable at zero along this curve, by the branch property. [The gauge](../../Lean/FiniteLevel/LoopMarkedFixedGauge.lean) is a normalized link of a linear angular potential, hence differentiable there and identity at zero. Alternatively, in [the marked path](../../Lean/FiniteLevel/LoopMarkedPanelTrace.lean) each pull has a [stage](../../Lean/FiniteLevel/LoopMarkedMatrixStage.lean) whose read gives outgoing angular entries by evaluating a fixed absolutely summable series, real analytic near zero. The outgoing entries vanish at zero by the chart inverse and the field identity of the stage. The curves only need to be defined and differentiable near zero, since we can extend arbitrarily off this interval. Iterating in [the actual backward order](../../Lean/FiniteLevel/LoopMarkedTracePlan.lean) now gives a flat fine field near zero. The allowed neighborhood may shrink with the history.

Every terminal flat field has a representative with constant commuting links, each a root of a period holonomy. To see this, take parallel transport $U(x)$ from the origin on the integer cover. The period matrices $H_i$ commute, with $U(x+M_i e_i)=H_i U(x)$. Simultaneously diagonalize the $H_i$ and choose commuting roots $A_i^{M_i}=H_i$ with eigenangles at most $\pi/M_i$ in absolute value. The gauge $(\prod_i A_i^{x_i})^{-1}U(x)$ is periodic and gives exactly the links $A_i$. This includes central period matrices. In the [actual angular chart](../../Lean/Regulator/AngularGate.lean) the link map is [matrix exponential](../../Lean/Regulator/SUExponential.lean) in fixed linear coordinates scaled by $t/2$. Consequently the constant representative has commuting logarithms $v_0$ with

```math
 \|v_0\|_\infty\le C/(t\min_i M_i)<\min(c/2,1/4)
```

once the shape is sufficiently large for the chosen setup. Here $c$ is the Wilson chart radius. The entire ray $s v_0$ gives flat fields.

For the given square use [availability](../../Lean/Wilson/WilsonWindow.lean) with the multiplicity-four witness in [the square argument](../../Lean/FiniteLevel/LoopMarkedExitSquare.lean). Each [output](../../Lean/FiniteLevel/LoopMarkedPanelOutput.lean) includes a history identifying the final matrix at **each slot** with that fine link, or its required inverse, evaluated after the full stationary lift. Its [chart series](../../Lean/FiniteLevel/LoopMarkedMatrix.lean) is [real analytic](../../Lean/Regulator/AnalyticEvaluation.lean) on the open unit polydisk and agrees with the physical matrix on the closed Wilson chart. The ordered matrix product along $s v_0$ therefore has a real-analytic extension to an open interval containing $[0,1]$. It equals $I$ near zero by the preceding argument, since a square has zero integer displacement. Hence the stationary holonomy is exactly $I$ at $v_0$. We continued only this finite product, without extending a global minimization property.

## 3. A uniform neighborhood at fixed shape

The continued word has a modulus near this representative independent of the entire history. The [last pull](../../Lean/FiniteLevel/LoopMarkedPanelTrace.lean) at positive depth has an incoming matrix price $w/\ell^{n-1}$ at each slot, where $w$ depends only on the common setup. The norm domination in [stage_norm and last_radius](../../Lean/FiniteLevel/LoopMarkedCoverChart.lean), used in [real_radial](../../Lean/FiniteLevel/LoopMarkedCoverRadius.lean), bounds the **full** outgoing entry series for the matrix minus $I$ by this same number. In particular the [absolute coefficient sum](../../Lean/Regulator/AbsoluteSeries.lean) is bounded by it.

For $`\|v\|_\infty,\|v_0\|_\infty\le\min(c,1/2)`$ the difference of any monomial of positive degree $j$ is bounded by

```math
 j\,2^{1-j}\|v-v_0\|_\infty\le\|v-v_0\|_\infty.
```

This follows by telescoping its $j$ factors. The constant terms cancel. Thus each entry varies by at most $`w\ell^{1-n}\|v-v_0\|_\infty`$. Pass to operator norm at cost $4$ by [the matrix bound](../../Lean/Wilson/WilsonWord.lean). Telescope the products at $v$ and $v_0$ by replacing one matrix at a time, keeping unitary products to either side. Since the length satisfies $`4a\le2(\max_i M_i)\ell^n`$, the norm difference, and hence the deviation of the normalized trace from $1$, are bounded by

```math
 8(\max_i M_i)\ell w\,\|v-v_0\|_\infty .
```

Fix $\delta>0$. At each flat terminal field use the fixed gauge of §2 throughout a neighborhood of that field. By the local matrix logarithm near $I$, after increasing the shape threshold of §2 if necessary, there is an open neighborhood on which the angular representative satisfies the preceding chart conditions and the last bound is at most $\delta$. These neighborhoods are independent of $n,\beta$, the history and the square. Their union contains the flat locus. The complement is compact and the terminal Wilson energy is continuous there with no zeros. Choose $S_0>0$ strictly below its minimum, or any positive $S_0$ if the complement is empty. This yields an allowed representative at every field of energy at most $S_0$. The [deterministic test](../../Lean/FiniteLevel/LoopMarkedExitCalm.lean) is existential in the representative. The integrated [majorant](../../Lean/FiniteLevel/LoopMarkedExitMajor.lean) uses only the measurable exceptional set and requires no measurable gauge selection.

## 4. Normalization and scope

Take $0<\delta<\varepsilon/16$, then $0<\theta'\le\theta$ with $e^{\theta'}-1\le\delta$. Impose the two [late bounds](../../Lean/Wilson/WilsonAdmissible.lean) for $\theta'$ and $\theta$ on the same history. [The single ceiling](../../Lean/Wilson/WilsonParameters.lean) at $\theta'$ bounds the [noise](../../Lean/Wilson/WilsonCalmNoise.lean) on the whole chart by $\delta$. Together with §3 this proves the deterministic test with tolerance $2\delta$, using the same addition as in [calm_ball](../../Lean/Wilson/WilsonCalmBall.lean). The [uncut comparison](../../Lean/Wilson/WilsonCalmTarget.lean) at $\theta$ bounds the claimed deviation by

```math
 8\delta+(e^\theta+1)
 \big(\mathrm{exitPrice}+\exp(\mathrm{terminalLog}(S_0))\big).
```

Both prices [tend to zero](../../Lean/Wilson/WilsonDiscount.lean) for this fixed $M,S_0$ as $\beta$ increases, uniformly over the stated depths. This proves the proposed estimate.

Taking $\varepsilon=1/4$ gives [regular squares](../../Lean/Wilson/WilsonUniform.lean) with area coefficient zero and hence [raw lattice bounds](../../Lean/Wilson/WilsonLattice.lean) for the whole half-side range. The ratio of the pair expectation to the product of its two single expectations has modulus at most $20e^\theta(S/(u+1))^\theta$ for $0\le 2u\le S$, with normal period $S$. Each tilted mean has real part at least $1/2$.

There is also a simple consequence for the bare mean, already applicable in the checked smaller-side range. With the [single output](../../Lean/Wilson/WilsonWindow.lean), [full_of_output](../../Lean/Wilson/WilsonShort.lean), [step](../../Lean/Wilson/WilsonCeiling.lean), the [per-layer fee](../../Lean/FiniteLevel/LoopMarkedExitSlice.lean) and [row scaling](../../Lean/FiniteLevel/LoopMarkedCoverUnits.lean) give

```math
 \lambda_C\le n\,\mathrm{feePerLayer}(4a)
 =6na\,\mathrm{rowFee}(s,\delta_{\rm row},1,w)/\beta_0\le n\theta.
```

Here $s,\delta_{\rm row}$ denote fixed row parameters. Thus $\Re\langle W_C\rangle\ge\frac12 e^{-n\theta}=\frac12(N_i/M_i)^{-\theta/\log\ell}$. This allows decay with refinement. Decreasing $\theta$ may require increasing $\beta$.

On [cubes](../../Lean/Wilson/WilsonCubicPeriod.lean) at nonnegative integer level take $M_i=10h$, $h$ sufficiently large, and $\beta=10h/z$ for sufficiently small fixed physical period $z>0$. The [Setup structure](../../Lean/Wilson/WilsonBoxPeriods.lean) can now be built directly with side threshold $`t_*=5`$. Indeed $a/(h\ell^n)\le5$ ensures $2a\le10h\ell^n$ on both spatial axes. Apply the raw bound at the origin with axes $0,1,2$ to obtain its exposure field for all sufficiently large $n$. The other fields are unchanged. This bypasses the sufficient condition $`t_*\le1`$ of the helper constructor. The subsequent argument from Setup applies to countably many side parameters $0<s\le5$, hence physical sides $sz/10\le z/2$, including $z/8$ at $s=5/4$. One may take $8\mid h$ for alignment. The physical period threshold can depend on $h$ and $\theta$. The argument gives neither an exact perimeter exponent nor convergence without extraction, a positive connected signal, spatial momentum tightness or an infinite-volume gap.
