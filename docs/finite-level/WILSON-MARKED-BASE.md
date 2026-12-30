# Wilson readings around their stationary values

Work on the **same retained signed fiber** as in [the clearing estimates](WILSON-MARKED-COVER.md), with the same cut, admissible setup, plan, valuation, geometric constants and order of quantifiers. Each change below is an estimate of the actual conditional ratio on that fiber. No nonnegative field measure is substituted for a signed one. The statements on origin readings refer to the terminal chart angle $v=0$, which is a particular background, not an integral over the terminal variables.

## 1. A comparison without charging the whole stationary word

Let $C$ be a Wilson word of $n$ links or a product of words of total length $n$. Put $x=n/\beta_0$, $q=1/\beta$ and $\beta_0=\ell^J\beta$. Write

$$
 W_C(v)=C(\mathrm{back}(\exp_t v)),\qquad
 A_C(v)=e^{r_C}\ \mathcal U_C(\exp_t v)/\mathcal J(\exp_t v)
$$

using the successive stationary fields of the actual plan. For a single loop we claim every ordered pair of slots and take $r_C=\lambda(C)$ as in Section 5 of the clearing estimates. For two loops we claim precisely the pairs in the same trace and take $r_{CD}=\lambda(C)+\lambda(D)$. This identity of factors holds on the same plan. The curves need not be coarsened by choosing approximate lattice words.

With $G=2(D_2+D_4)\ell w$, $c=3(4d)^2/2$, $F=4d\ell w$ and $D=1+3B e^K|\mathrm{siteFee}(\ell,\mu)|$ as in that note, define

```math
 M=3cDG,\quad E=13 M\cdot 3cG,\quad A=4d\cdot 2D_4\ell w,\quad
 P=13 M F+4d\rho\ell w.
```

Here $\rho$ is the parameter called gain. For every terminal angle with $`\|v\|\le b\le1`$, the [single-loop result](../../Lean/FiniteLevel/LoopMarkedRadiusSolo.lean) is

```math
 |A_C(v)-W_C(v)|\le \exp\{x[P\|v\|+(E+A)q]\}-1.
 \tag{B1}
```

In particular at the [identity](../../Lean/FiniteLevel/LoopMarkedRadiusIdentity.lean) the error from one tends to zero with $xq$, with all constants fixed. There is no direct $n/\ell^J$ charge for the stationary field in this comparison. That distinction matters at large terminal coupling with $n/\beta_0$ prescribed.

Under (C2) with separation credit $a$, [the general estimate](../../Lean/FiniteLevel/LoopMarkedRadiusGain.lean) adds $2c\sum_u\sum_{i,j\ \mathrm{unclaimed}} |A^u_{ij}|$ to the exponent of (B1). Here $A^u$ is the Gram matrix at level $u$. This addition is at most $4cxG e^{-a}$. Thus, for $b,q\le1$, use

```math
 C_*=P+E+A+4cG e^{-a}.
```

For a pair the [simultaneous comparison](../../Lean/FiniteLevel/LoopMarkedBasePrediction.lean) takes one common $B$ for the two loops and their product. Denote their scaled lengths by $x_C,x_D$ and put $x=x_C+x_D$. Since $|W_C|,|W_D|\le1$ and $W_{CD}=W_CW_D$, the [connected bound](../../Lean/FiniteLevel/LoopMarkedBaseConnected.lean) is

```math
 e^{\lambda(C)+\lambda(D)}
 \left|\frac{\mathcal U_{CD}}{\mathcal J}
       -\frac{\mathcal U_C}{\mathcal J}\frac{\mathcal U_D}{\mathcal J}\right|
 \le 2(e^{C_*x}-1).
 \tag{B2}
```

This uses no division by either solo reading. [The square-pair specialization](../../Lean/FiniteLevel/LoopMarkedBaseSquare.lean) is for the translated physical loops and the same actual signed panel as before.

To see (B1), activate all deterministic fillers first. For **every subset** of these fillers, multiply the matrices at the selected slots and insert identities at the others. Each matrix is unitary. In an occupied state $U$ the slot already in use is replaced by a matrix unit. Multiple occupancies of its physical index give zero. The exact [subset evaluation](../../Lean/FiniteLevel/LoopMarkedBaseSeed.lean) therefore has norm at most $d^{-|U|}$. This allows a [common deduction](../../Lean/FiniteLevel/LoopMarkedBaseAdvance.lean) of the total filler debt in every descendant estimate, including those with some fillers removed to clear an interval. Subtract the complete deterministic evaluation before telescoping over the later activations. [The remaining price](../../Lean/FiniteLevel/LoopMarkedBaseDebt.lean) is bounded by

```math
 13n M q\left(\|v\| F/\ell^J +3cG/\beta_0\right)
 + 2c\sum_u\sum_{i,j\ \mathrm{unclaimed}} |A^u_{ij}|.
```

The inherited mixed series is supported on terms with an angle. [Freezing](../../Lean/FiniteLevel/LoopMarkedRadiusFreeze.lean) gains $`\|v\|`$ on the full absolute norm. The [signed identity](../../Lean/FiniteLevel/LoopMarkedRadiusSigned.lean) then pays $`x(Aq+4d\rho\ell w\|v\|)`$ for the error and mixed series together. This gives the stated coefficients exactly after using $\ell^J=\beta_0 q$.

## 2. A quadratic gain for two traces at the identity

At $v=0$ the unclaimed coupling of slots in distinct traces gives zero when inserted by itself. It contributes a sum of products of two traces with just one Lie generator each. [Both orientations vanish](../../Lean/FiniteLevel/LoopMarkedQuietEmpty.lean), and the [tag contractions](../../Lean/FiniteLevel/LoopMarkedQuietStock.lean) implement this statement on the exact repeated matrix panels.

Here is how to use that cancellation in the presence of all other insertions. At the identity the total balanced clearance debt is [at most](../../Lean/FiniteLevel/LoopMarkedQuietDebt.lean) $D_0=xEq$. The direct cost of unclaimed packets is at most $Y=xR$, with $R=2cG e^{-a}$, and the total ordinary debt $t$ is at most $D_0+2Y$. Compare the activation process for an arbitrary prefix with the empty process, starting at a possibly occupied set $U$. Each insertion costs its usual debt plus twice its cost if its interval touches the set of occupied physical slots. The majorant is at most $e^t$. Thus the [prefix difference](../../Lean/FiniteLevel/LoopMarkedQuietAccount.lean) costs at most

```math
 (t+2M q\,|\mathrm{footprint}(U)|)e^t .
```

For an unclaimed packet at the empty state, subtract the vacant evaluation exactly. Its nonzero coefficients [use just the two endpoints](../../Lean/FiniteLevel/LoopMarkedQuietAct.lean). Hence its cost is multiplied by $(t+4Mq)e^t$. [Summing over the activations](../../Lean/FiniteLevel/LoopMarkedQuietSeparate.lean) gives

```math
 |A^{\mathrm{lead}}_{CD}(0)-1|
 \le [D_0+Y(D_0+2Y+4Mq)]e^{D_0+2Y}.
```

The analytic error is bounded by $(e^{xAq}-1)e^t$. The [combined estimate](../../Lean/FiniteLevel/LoopMarkedQuietJoint.lean), with [explicit constants](../../Lean/FiniteLevel/LoopMarkedQuietRates.lean), is

```math
 |A_{CD}(0)-1|\le
 x\,[q(E+A+4RM)+xR(qE+2R)]\,e^{x[q(E+A)+2R]}.
 \tag{B3}
```

In particular this has order $xq+x^2$ for bounded $x,q$ and fixed $a$. The product of solos has error at most $e^{xq(E+A)}-1$ from one by (B1). Adding the two estimates gives the same order for the left side of (B2) at the identity. None of these conclusions requires a bound on a derivative of the terminal density.

## 3. All forward and reverse time separations

The preceding bounds used $2e^{-a}$ for the sum over unclaimed levels. This is poor near contact where $a$ is negative. Instead [count the levels up to zero](../../Lean/FiniteLevel/LoopMarkedLagCoupon.lean) and use a geometric series thereafter. For the weight

```math
 R(a)=\begin{cases}3-a & a<0,\\ 2e^{-a}&a\ge0,\end{cases}
```

one has $e^{-\max(a,0)}+R(a+1)\le R(a)$. Distance is nonnegative, so the larger of zero and the charge $a+u$ is always available. [The new sum](../../Lean/FiniteLevel/LoopMarkedLagChain.lean) for the absolute unclaimed Gram weight is at most $xG R(a)$, even if the two copies represent the same physical links. At coincidence take $a=-J$. The claim flags still distinguish the two copies and retain only the within-trace pairs, with the same reach and multiplicity prices.

Let $S$ be the input time period and $j$ the shorter integer time separation, $0\le2j\le S$. The plan implies $S=M_{\rm time}\ell^J$. For $\sigma>0$ put $\nu=\min(1,\sigma)/2$ and $C_0=3+6\sigma-2\log\nu$. When $j>0$ use $\alpha=\nu(j+1)/S$ in (C3). Indeed $\alpha\le\sigma j/\ell^J$ and $\alpha<1$. Then $a=2\log\alpha-6\sigma$. At zero use $J\le2\log S$. In both cases [the level sum](../../Lean/FiniteLevel/LoopMarkedLagAlpha.lean) satisfies

```math
 R(a)\le C_0+2\log\bigl(S/(j+1)\bigr).
```

With the two-copy constants, $x=(n_C+n_D)/\beta_0$, and

```math
 \gamma=4 c G x,\qquad
 L(r)=\exp\{x[Pr+(E+A)q+2cG C_0]\},
```

[the actual pair estimate](../../Lean/FiniteLevel/LoopMarkedLagSquare.lean) gives, including coincidence,

```math
      |A_{CD}(v)|\le L(\|v\|)\left(\frac S{j+1}\right)^\gamma .
 \tag{B4}
```

Here $C,D$ may be any two squares with the same oriented planar sides as in Section 6 of the clearing estimates. Only a lower bound $j$ on their transverse cyclic distance is needed. This estimate uses the signed push with all inherited activities and the same separate Gram corrections as at positive lag.

## 4. A normalized signed integral and time smearing

Let $\Omega$ be the saturation under all gauge transformations of the **closed** terminal chart. This is compact. The input marked numerator of a pair is obtained by multiplying the original signed density by the product of the two normalized traces. At each step both the marked and unmarked densities are pushed through exactly the same retained kernel. Define, for either direction of translation of a square $C$ and its translate $D_j$,

```math
 B_j=\frac{e^{\lambda(C)+\lambda(D_j)}}{Z_0}
          \int_\Omega \mathcal U_{CD_j}(Y)\,dY.
```

Here $dY$ is the actual terminal Haar product and $Z_0>0$ is the **uncut input normalization**. The numerator still has the indicated restrictions. The [push remains measurable, integrable and gauge invariant](../../Lean/FiniteLevel/LoopMarkedLagOrbit.lean). Multiply (B4) by the modulus of $\mathcal J$, extend through gauge orbits and use $\mathcal J.\mathrm{mass}/Z_0\le4$. It follows [after the signed integral](../../Lean/FiniteLevel/LoopMarkedLagSmear.lean) that

```math
 |B_j|\le4L(b)\left(\frac S{j+1}\right)^\gamma .
```

For $0\le\gamma\le\theta<1$ and $0\le m\le\lfloor S/2\rfloor+1$, [the integrated window estimate](../../Lean/FiniteLevel/LoopMarkedLagIntegral.lean) is

```math
 \frac1S \sum_{j=0}^{m-1}|B_j|
 \le 4L(b)\frac{(m/S)^{1-\theta}}{1-\theta}.
 \tag{B5}
```

For example the [elementary summation](../../Lean/FiniteLevel/LoopMarkedLagSum.lean) applies weighted arithmetic-geometric mean to $j^{1-\theta}(j+1)^\theta$, obtaining the upper bound $j+\theta$. Rearrange and telescope the powers of consecutive integers.

For every prescribed $0<\theta<1$, fix the terminal grid and take the terminal coupling sufficiently large. Then $\gamma\le\theta$ and $L(b)\le e^\theta$ simultaneously for **all** square sizes and depths allowed by the schedule. Indeed $x\le4M_i/\beta$ by the half-period side condition on either planar axis $i$. [The joint selection](../../Lean/FiniteLevel/LoopMarkedColdScheme.lean) first chooses the setup at fixed integer level, the dilation and repeated-label choices as before, then the aspect test, a sufficiently roomy admissible terminal shape and the desired $\theta$. The late coupling threshold may depend on this shape and on $\theta$. Beyond the threshold, for any depth above the common minimum the **same** measured history supplies all squares, starting points and both directions. [No absolute mass can concentrate at contact](../../Lean/FiniteLevel/LoopMarkedColdDecay.lean) in the retained, normalized sample measure as the relative window width goes to zero. This includes the coincident sample itself.

## 5. A comparison with the uncut integral by charging the first rejection

There is a way to price removal of **both** restrictions, the step cuts and the terminal tube, without comparing the unconditioned variation at full input scale with $Z_0$. This part is an exact finite-history inequality. Smallness of its right side is a separate question.

Use $i$ for the terminal depth, $\beta_h=\beta_0/\ell^h$, and $J_h,U_h$ for the retained unmarked and marked densities at prefix $h$. Both start at the actual input, with $U_0=J_0 C$. Clip them by the gauge saturation of the closed chart at their own grid for $h>0$ and leave $h=0$ untouched. Denote clipping by $P_h$. At each step let $K_h$ be its recorded cut transition and $K'_h$ its further restriction to output in the saturated chart. For every admissible gauge invariant input density $f$,

```math
 P_{h+1}K_h f= K'_h P_h f .
```

Indeed on a chart output, the accepted high-variable fiber [returns inside the input saturation](../../Lean/FiniteLevel/LoopMarkedExitInside.lean), including at the boundary. Apply gauge covariance for any other representative. Both sides vanish elsewhere by [the clipping identity](../../Lean/FiniteLevel/LoopMarkedExitMask.lean). This is why one may iterate the extra restriction even though the recorded plan only needs the terminal restriction.

Let $p_h$ be the probability of rejection of $K'_h$ against its normalized unrestricted transition. Define

```math
 D_h=\int |P_h J_h(X)|\,p_h(X)\,dX.
```

These are **unmarked absolute prices**. Each is at most the variation of the failure test on the unmarked law before clipping. For $a_h\ge0$ such that $`|P_h U_h|\le a_h |P_h J_h|`$ at each strict prefix, the [one-step rejection identity](../../Lean/FiniteLevel/LoopMarkedExitTest.lean) gives the [telescoping bound](../../Lean/FiniteLevel/LoopMarkedExitInput.lean), for any scalar $z$ and any admitted panel,

```math
 \left|z\langle C\rangle_{\rm uncut}-\frac z{Z_0}\int P_i U_i\right|
 \le \frac{|z|}{Z_0}\sum_{h<i}a_h D_h.
 \tag{B6}
```

The left side uses the same uncut normalization in both terms. The inequality requires no positivity of the retained complex densities.

For a single all-claimed contour, write $\lambda_h$ for its full prefix Gram charge. [One additional layer](../../Lean/FiniteLevel/LoopMarkedExitSlice.lean) increases it by at most $`s_*=\tfrac32 xG`$. Keep the fixed dilation, setup, label count and geometric bounds as above. Let $I$ be the depth threshold beyond which the clearing hypotheses hold at every coupling at least $\beta$. There is a **single** $`D_*`$ of order $x$ with constants independent of depth such that

```math
 a_h=\exp(D_*-\lambda_h)
```

works at every prefix including zero. For $`0<h<I`$, [the elementary polynomial estimate](../../Lean/FiniteLevel/LoopMarkedExitEarly.lean) costs at most $2cxG$ per layer in the exponent. [Adding the full tilt and the tag bills](../../Lean/FiniteLevel/LoopMarkedExitAllowance.lean) costs at most

```math
 x\left[I(2c+3/2)G+4d(2D_4+\rho)\ell w\right].
```

For $h\ge I$ use the single-loop clearing estimate with separation credit at $\alpha=1$, allowed since every pair is claimed. [Take the maximum](../../Lean/FiniteLevel/LoopMarkedExitCover.lean) of these two budgets and zero for $`D_*`$.

Set $T_i(s)=\sum_{h<i}e^{(i-h)s}D_h$. The exponent counts the failed transition too. [Matching the prefix bounds](../../Lean/FiniteLevel/LoopMarkedExitMatch.lean) and [discounting by the consumed tilt](../../Lean/FiniteLevel/LoopMarkedExitDiscount.lean) now give

```math
 \left|e^{\lambda_i}\langle C\rangle_{\rm uncut}-
      \frac{e^{\lambda_i}}{Z_0}\int P_i U_i\right|
 \le e^{D_*}T_i(s_*)/Z_0 .
 \tag{B7}
```

For instance the sufficient hypothesis $D_h/Z_0\le C_0 e^{-c_0\beta_h}$ with $C_0,c_0\ge0$ and $`1+s_*\le c_0\beta`$ at terminal coupling gives [the bound](../../Lean/FiniteLevel/LoopMarkedExitBridge.lean) $`C_0 e^{D_*-c_0\beta}`$. Use $T_{h+1}(s)=e^s(T_h(s)+D_h)$, $\beta_h\ge2\beta_{h+1}$ and $2\le e$. The hypothesis concerns the input coupling of each transition. A small unsigned sum without these scale weights need not suffice.

## 6. Unrestricted distance from the trivial response

[Common selection with funds](../../Lean/FiniteLevel/LoopMarkedExitSchedule.lean) keeps the same window conclusion as Section 4 and the fixed angular budgets needed to follow all prefixes. At sufficiently large coupling it gives $1\le\beta$ and the required clearing range for every higher coupling and depth at least $I$. [The square comparison](../../Lean/FiniteLevel/LoopMarkedExitSquare.lean) applies to every planar square of positive side at most half each in-plane lattice period. This is for a single fundamental square on the plan supplied by the construction. No additional random choice of cuts is needed.

Let $E$ be a measurable exceptional set on the terminal grid. Suppose that for each $Y\in\Omega\setminus E$ **some** representative $\exp_t v$ with $`\|v\|\le b`$ satisfies

$$
 \exp\lbrace x[P\Vert v\Vert+(E_{\mathrm{row}}+A)/\beta]\rbrace-1
       + |C(\mathrm{back}(\exp_t v))-1|\le\eta .
 \tag{B8}
$$

Here $E_{\rm row}$ is the constant called $E$ in Section 1, and $\eta\ge0$. The only loop term in this test is the deterministic stationary word. It does not involve the conditional marked ratio. By (B1) the adjusted ratio differs from one by at most $\eta$ there. Everywhere on $\Omega$ its modulus is at most $e^{D_*}$. Since the actual ratio is gauge invariant and the denominator is nonzero on the chart, [a measurable upper bound suffices](../../Lean/FiniteLevel/LoopMarkedExitMajor.lean) and one need not select the representatives measurably.

Write $m(E)=\int_E|J_i|$ with terminal Haar measure. The [unmarked error](../../Lean/FiniteLevel/LoopMarkedExitUnmarked.lean) in replacing $Z_0$ by $\int P_i J_i$ is at most $T_i(0)$. Thus (B7), [the terminal integral comparison](../../Lean/FiniteLevel/LoopMarkedExitUnit.lean) and $\int|J_i|\le4Z_0$ yield [the uncut estimate](../../Lean/FiniteLevel/LoopMarkedExitOne.lean)

```math
 |e^{\lambda_i}\langle C\rangle_{\rm uncut}-1|
 \le \frac{e^{D_*}T_i(s_*)+T_i(0)}{Z_0}
      +4\eta+(e^{D_*}+1)\frac{m(E)}{Z_0}.
 \tag{B9}
```

This makes no lower-bound assumption on the marked integral. A right side less than one gives a strictly positive real part of the tilted expectation. Proving such a right side uniformly requires control of the unmarked prices and of (B8) at the same scales.

## 7. The failure test on a recorded history

The usual positive-law test of the recorded cut alone does not immediately pay for $D_h$. It omits accepted transitions landing outside the chart. Also the tube at the Wilson radius can be smaller than the localization patch of the retained density. In the implementation the Wilson radius in this section is called $c$, with $0<c<b_{\rm record}$. In Sections 1–6 this Wilson radius was denoted by $b$.

**Deterministic step.** Suppose the recorded window accepts every pair with input faces and prediction noise both within $r_0>0$. There are a height $m_0$ and $0<r_1\le r_0$, independent of the window, at which [the same conclusion holds for the restricted window](../../Lean/FiniteLevel/LoopMarkedExitTunnel.lean) on all sufficiently tall output grids. Indeed inscribe a uniform small-link ball in the chart. The small-gauge theorem places sufficiently flat outputs inside this ball up to a gauge transformation. Reduce the input and noise thresholds together until the coarse defect estimate ensures this flatness. Thus the extra condition is automatic on that event.

**Positive laws.** Work on one recorded schedule with forward acceptance at $r_0$, the link-ball tests at all positive levels, and the unrestricted return bounds at $r_1$ for every sufficiently high coupling, with matching level, dilation, height, volume bound and positive-law price constants. The terminal grid must meet these height, coupling and volume bounds. [The proof of clipped evidence](../../Lean/FiniteLevel/LoopMarkedExitRare.lean) lowers the threshold on the old history without changing its kernels. Only the current **test** uses the further restricted transition. Its two unrestricted positive probabilities are at most $\exp(-d_3\beta_h)$, where $d_3=12\gamma/\ell$ in the return bounds, and the retained moment test is unchanged. At the bare grid no moment input is required.

**Signed price.** Suppose also that the schedule supplies the `Energy`, `Periods`, balanced ledger, `CapReturn` and `Tunable` data with the corresponding constants, at fixed terminal grid and coupling, and the same positive-test rate $d_3$. Let $`v_{\rm box}=\#M/\beta^3`$ and write $p$ for its tuned budget, $H_3$ for its return constant. The [one-test inequality](../../Lean/FiniteLevel/LoopMarkedExitCash.lean) and [iteration](../../Lean/FiniteLevel/LoopMarkedExitLedger.lean) bound

```math
 D_h/Z_0\le \exp\{\mathrm{compactPrice}(h)+p.\mathrm{cap}(\beta_h)\}.
```

The transport part of the first term is
$`\mathrm{rateCost}\,v_{\rm box}(\beta_h-\beta)/(\ell-1)`$.
The second term includes
$`-\mathrm{rateCost}\,v_{\rm box}\beta_h/p.a`$, where $0<p.a\le\ell-1$. With zero residual, these charges [cancel in the upper bound](../../Lean/FiniteLevel/LoopMarkedExitOffset.lean), yielding [simultaneously](../../Lean/FiniteLevel/LoopMarkedExitTuned.lean)

```math
 D_h/Z_0 \le 8 e^{H_3+p.K} e^{-d_3\beta_h/4},\qquad h<i .
 \tag{B10}
```

Crucially $p.K$ is the fixed part of the budget. [Retaining the history in the construction of the Wilson plan](../../Lean/FiniteLevel/LoopMarkedExitIdentified.lean) gives precisely the failure hypothesis in (B7), with $c_0=d_3/4$. This step requires the stationary channels and the Wilson-step data on that same schedule. The equality of two terminal grids and flows would not by itself identify their intermediate rejection prices.

**Terminal tail.** Take $`E=\{Y:\mathrm{energy}(Y)>S_0\}`$ for $S_0>0$. Under the corresponding terminal link-ball, energy, period, admissibility and positive price hypotheses, including a terminal tail threshold $d_1\ge0$, [the variation estimate](../../Lean/FiniteLevel/LoopMarkedExitFar.lean) at positive depth is

```math
 \frac{m(E)}{\mathrm{scale}(J_i)}
   \le \exp\{p.K+p.Lv_{\rm box}\beta-d_1/2\}.
```

Here the denominator is the positive calibration scale. Using the recorded mass identity and the terminal case of the return inequality adds at most $\log 8+H_3$ to the exponent when switching to $Z_0$. For fixed $M,S_0,d_1$ and positive moment strength, the terminal tail threshold is eventually available at large coupling. One cannot take $S_0$ to zero with the mesh using only that statement.

**Scope.** These are conditional estimates on an identifiable recorded schedule. The common selection of Section 6 does not by itself export all the extra witnesses used in Section 7. The next step is to retain the forward and link-ball tests in that same selection and check the smaller threshold against its unrestricted return range and the retuned budget. One must also control the deterministic word in (B8) uniformly on the small-energy set. Even a flat field can have a nontrivial winding holonomy. The stationary test for a contractible square cannot simply be extended to winding loops. The stronger unrestricted comparison here is for a single all-claimed contour. For pairs (B5) remains a restricted result, and (B6) still needs prefix prices compatible with both tilts. These arguments do not establish a nonzero thin-loop continuum limit.
