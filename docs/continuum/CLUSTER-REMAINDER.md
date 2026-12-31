# The interacting remainder in the level-one clover test

The [continuum proof](PARITY-PROOF.md) distinguishes the two orientations of the signed level by the strict sign of one continuum correlation. This note describes the first integration and the local estimates in the cluster expansion. The [propagation proof](PROPAGATION.md) constructs the histories of the physical clovers, follows the connected field and bounds the higher orders through the interacting integral. It leaves a comparison of low-order terms near the physical separation.

| Question | What Lean establishes |
| --- | --- |
| Does the expansion start from the physical determinant? | [Yes, on small cubes](../../Lean/Observables/ParityStartResult.lean). Genuine signed ladders supply the first step on arbitrarily fine grids. |
| Which coefficient measures the Wilson phase? | [A symmetric second variation](../../Lean/Observables/ParityWilsonBox.lean) gives the quadratic part of the first bulk phase on the entire finite high-field box. |
| Can the quadratic kernel be measured locally? | [Two-coordinate probes](../../Lean/Observables/ParityWilsonUniform.lean) recover the rescaled kernel with error $O(1/F)$ in an exponentially weighted row norm. |
| Does that coefficient give the entire leading odd response? | [Two contributions remain at order six](../../Lean/Observables/ParityWilsonLayer.lean). One is a Gaussian third cumulant with the Wilson phase. The other contains the quartic phase and terms involving the first grade of the action. |
| What is the multiscale error? | [For a controlled history](../../Lean/FiniteLevel/JetExpansion.lean), the error is quadratic in $z=g_3^2d/4$ before division by $d$. [Such histories exist](../../Lean/Observables/ParityCarryTheorem.lean) on the small cubes used here. |
| Where must a sign be proved? | [On a bounded number of scales](../../Lean/Observables/ParityLagSign.lean) near the physical separation. The number of integration variables can still grow. |

## Normalization and order of limits

Use the [test grids](PARITY.md#a-shorter-route-if-only-the-sign-is-needed) with cube side $L$, separation $d=L/(8m)$, $n=2(j+1)$, mesh $a=L/(8mn)$ and $g=g_3^2>0$. At level one, the two incoming fields are $d^3Q_{00}$ and $d^3Q_{01}$ at their specified sites. Write $Z$ for the **normalized expectation of their product** in this note. The partition function is already divided out.

```math
\mathrm{Im}\, Z=d^6 P_{1,a}(d)=d\,W_{m,j}^{\mathrm{full}},
\qquad W_{m,j}^{\mathrm{full}}\longrightarrow d^5 P_1(d)
\quad (j\to\infty,\ m\ \text{fixed}).
```

[The initial identity](../../Lean/Observables/ParityCluster.lean) uses the unrestricted signed integral. $W^{\mathrm{full}}$ differs at finite mesh from the cutoff ratio $W$ in [the direct integral criterion](PARITY.md#the-remaining-signed-estimate). One can work entirely with $W^{\mathrm{full}}$ here.

At a blocking step write $F=\beta/\ell$ for the output coupling and $\epsilon$ for the size of the high-field fluctuations. With input coupling $\beta=4/(ag)$ the physical variables obey

```math
F\epsilon^2=1,\qquad z=gd/4,\qquad x=zF=\frac{d}{\ell a}.
```

Thus $x$ is the separation in units of the output mesh. An error of order $z^2$ for $Z$ gives an error of order $d$ for the scaled sign test at fixed $g$.

## One actual step

[The bare clover chart](../../Lean/Observables/ParityBareChart.lean) expands the local Wilson words and keeps the reference subtraction in a constant. [The size calculation](../../Lean/Observables/ParityBarePair.lean) gives each insertion weight $K F x^3$. [The signed start](../../Lean/Observables/ParitySignedStart.lean) uses the original determinant at $k=1$. For any positive flow parameter and coupling, sufficiently small cubes admit a fixed blocking scheme and arbitrarily large $m$, each with arbitrarily fine admissible $j$. The construction uses $m=r\ell^u$ and $j+1=\ell^w$ with a fixed stopping grid.

The direct increment at this step is the conditional connected pair at the identity coarse field. The expectation over the next coarse field is still to be taken. A [constant color rotation](../../Lean/FiniteLevel/JetGauge.lean) eliminates linear high-field marks. [Reality of all positive-degree clover coefficients](../../Lean/FiniteLevel/JetRealMark.lean) follows by restriction to real rays, even with complex reference constants. Hence [the order-four direct term is real](../../Lean/Observables/ParityRealJets.lean).

### Reading the quadratic phase from the determinant

Fix the actual zero-background chart $T$ and a real high field $X$. Let $D(X)$ denote the determinant of the Wilson matrix at the displaced links. Define

```math
q(z)=z/\overline z,\qquad
b(X)=\frac12\arg\left(\frac{q(D(X))}{q(D(0))}\right).
```

[The packet identity](../../Lean/Observables/ParityPhaseChart.lean) proves nonvanishing on the unit perturbations and cancels the real prefactors. At the origin the logarithm of the normalized packet is zero. For every $X$ in the high-field box,

```math
H_T(X)=\lim_{r\to0,\ r\ne0}
\frac{b(rX)+b(-rX)}{2r^2}
=\mathrm{Im}\,U_{2,2}(X).
```

Here $U_{p,h}$ is the part of the bulk logarithm of grade $p$ and polynomial degree $h$ in the high coordinates. The grade counts powers of $\epsilon$. A bulk term can have degree $p$ or $p+2$. The factor $1/2$ in the symmetric quotient makes $H_T$ the quadratic Taylor coefficient, or half the directional second derivative when expressed as a Hessian.

For a unit perturbation supported on $S$ with at most $2^{20}$ sites the [finite-amplitude measurement](../../Lean/Observables/ParityWilsonQuad.lean) uses $b_+(X)=(b(X)+b(-X))/2$. It satisfies

```math
\left|\frac{16b_+(X/2)-b_+(X)}{3}-H_T(X)\right|
\le \frac{17}{3}|S|\, C(\epsilon/r_0)^4 .
```

Here $C$ and $r_0$ are the row bound and coefficient radius of that chart. The two amplitudes remove degree four in grade two. The [infinitesimal proof](../../Lean/FiniteLevel/JetFullBox.lean) allows any number of sites. It lets the amplitude interval on which the argument is unambiguous depend on the finite grid. [The resulting identity](../../Lean/Observables/ParityWilsonCumulant.lean) holds pointwise before integrating. It requires no interchange of differentiation with Gaussian integration and gives no uniform lower bound on that interval.

### Measuring the kernel with two coordinates

Choose a single colour and write $e_i$ for a unit vector in that colour at free variable $i$. Define

```math
Y_{ij}^{\pm}=\frac{e_i\pm e_j}{2},\qquad
K_{ij}=H_T(Y_{ij}^{+})-H_T(Y_{ij}^{-}).
```

Both probes stay inside the unit box, even at $i=j$. [Polarization of the absolutely convergent series](../../Lean/FiniteLevel/JetPinSeries.lean) and [constant colour rotations of the displaced links](../../Lean/Observables/ParityWilsonColour.lean) show that the kernel is symmetric, with three equal colour blocks and no cross terms between different colours. The [identity on the full finite box](../../Lean/Observables/ParityWilsonForm.lean) is

```math
H_T(X)=\sum_{i,j}\sum_{b=0}^2 X_i^b\,K_{ij}\,X_j^b .
```

The same file proves that substituting this form in the Gaussian third cumulant gives the exact original phase contribution.

Replace each $H_T$ in $K$ by the finite-amplitude measurement above to obtain $\widehat K$. Let $D(i,j)$ be the distance between the anchors in output lattice units and $\rho$ the chart's positive output rate. With the same cutoff $\delta$ at every refinement, the [uniform estimate](../../Lean/Observables/ParityWilsonUniform.lean) is

```math
\begin{aligned}
F\sum_j e^{\rho D(i,j)}|K_{ij}|&\le\frac{2}{(24\delta)^2},\\
F^2\sum_j e^{\rho D(i,j)}|\widehat K_{ij}-K_{ij}|
&\le\frac{34}{3(24\delta)^4}.
\end{aligned}
```

The key point is [cancellation before taking absolute values](../../Lean/FiniteLevel/JetPinLocal.lean). A term missing either site contributes zero to the difference of the even parts. Each surviving term pays for [summing over the second site](../../Lean/FiniteLevel/JetPinRow.lean) within its own support. [The fourth-order terms](../../Lean/Observables/ParityWilsonLocal.lean) retain the same spatial weight. Hence the error for the rescaled kernel $FK$ goes to zero like $1/F$ in this norm, with no volume factor. The estimate controls a kernel in the initial high-field coordinates. Comparing it with the transverse Fourier multiplier after the subsequent integrations still requires an argument.

### The two contributions to the first odd increment

Use the product Gaussian conditioned on the retained high-field box. Denote expectation under this law by $E$. All marks below have been divided by their respective analytic weights $w_0,w_1$. Let $f_i$ and $p_i$ be the real quadratic and cubic parts of the two marks. Set $B=\mathrm{Im}\,U_1$ and

```math
A_*= \mathrm{Im}\,U_{2,4} + (\mathrm{Re}\,U_1)B.
```

For a pair of real test functions define

```math
\begin{aligned}
R(f,p)&=E[Bp+A_* f]-E[A_*]E[f],\\
J_*&=R(f_0f_1,f_0p_1+p_0f_1)
       -E[f_0]R(f_1,p_1)-R(f_0,p_0)E[f_1],\\
\kappa(H,f,g)&=\mathrm{Cov}(H,fg)
       -E[f]\,\mathrm{Cov}(H,g)-\mathrm{Cov}(H,f)E[g].
\end{aligned}
```

[The subtraction](../../Lean/FiniteLevel/JetPhaseSubtraction.lean) uses [integrability of both groups of moments](../../Lean/FiniteLevel/JetPhaseMoments.lean). [The residual formula](../../Lean/Observables/ParityPhaseResidual.lean) identifies $A_*$ directly in the incoming density. With $D_{\mathrm{step}}$ the conditional direct increment, [`initial_wilson`](../../Lean/Observables/ParityWilsonLayer.lean) gives

```math
\begin{aligned}
\left|\mathrm{Im}\,D_{\mathrm{step}}
   - w_0w_1\big[\kappa(H_T,f_0,f_1)+J_*\big]\right|&\le I_2,\\
|w_0w_1\kappa(H_T,f_0,f_1)|&\le I_1,\qquad
|w_0w_1J_*|\le I_1,\\
I_r&=K^2\left(\frac{8192\sqrt{4+2r}}{\delta}\right)^{4+2r}
       z^r x^{6-r}e^{-cx}\qquad (r=0,1,2).
\end{aligned}
```

Here $c>0$ is the separation rate and $\delta>0$ the high-field cutoff parameter. The two separate estimates have **the same order**. One cannot drop $J_*$ on the strength of these bounds. At fixed separation $x$ tends to infinity on the first step. [All three bounds tend to zero](../../Lean/Observables/ParityStartLimit.lean). The sign of this first increment alone would not settle the continuum test.

## The multiscale estimate

### Tail of a connected update

For a word in the high-field expansion let its order be the sum of the grades of its letters, with multiplicity. Fix the cutoff order $D$. The [word expansion](../../Lean/FiniteLevel/JetWordLift.lean) keeps a separate label on each exponential word. It assigns a weight using the smaller of $D$ and the order of that word. When words combine, the sum of their capped orders dominates the capped total. [Collecting coefficients](../../Lean/FiniteLevel/JetWordCollapse.lean) therefore preserves the full gain above order $D$.

For a three-dimensional Gaussian at each site, the existing row bound and cutoff slack (`Row` and `Spare`) imply the following [absolute tail bound](../../Lean/FiniteLevel/JetWordTail.lean) for the logarithm anchored at a site. Write $J_m$ for its coefficient at multiplicity vector $m$ and $p(m)$ for the total grade.

```math
\sum_{p(m)\ge D}|J_m|
\le \left(196608\,\sqrt{\max(1,D)}\,\frac{C\epsilon}{r_0}\right)^D
\le T_D,\qquad
T_D=\left(\frac{8192\sqrt{\max(1,D)}}{\delta}\epsilon\right)^D .
```

The [second inequality](../../Lean/FiniteLevel/JetPairSeries.lean) uses $24C\delta\le r_0$. It holds also with a uniform lower bound for the actual cutoff width in place of $\delta$. At even orders [the factorial estimate](../../Lean/FiniteLevel/JetPairGevrey.lean) gives

```math
T_{2q}\le q!\left[2e(8192\epsilon/\delta)^2\right]^q .
```

For example, for $D=2\lfloor F\delta^2/(8\cdot8192^2)\rfloor$ the upper bound on the tail is $\exp(1-F\delta^2/(8\cdot8192^2))$. The constants are large. The fixed-order estimates below require no choice of an optimal truncation.

Two types of terms must be transported. A fresh connected pair pays the two mark weights times exponential separation. A connected insertion formed at an earlier step is already a single field. Its mean has its own weight. [The paired bound](../../Lean/FiniteLevel/JetChosenRows.lean) controls both remainders for the same chosen chart, at any truncation. Each prefix retains orders strictly below its threshold.

| Contribution at scale $i$ | Orders retained | Error bound |
| --- | --- | --- |
| Connected pair formed at $i$ | 4 and 6 | $w_{i,0}w_{i,1} e^{-\sigma_i}T_8$ |
| Mean of the inherited connected field | 2 and 4 | $w_{i,*}T_6$ |

Here $\sigma_i$ is the separation cost. These are statements about a signed logarithm. Normalization is part of the coefficient identities. Gauge invariance rules out the linear marks and the symmetric high-field Gaussian kills odd total orders.

### What a history supplies

[`Cluster.History`](../../Lean/FiniteLevel/JetHistory.lean) starts from the normalized sample on the original grid. Each step supplies the signed chart, the two marks and the inherited field. Its output agrees with the next input as a law and a function on configurations. The main quantitative hypotheses, with constants independent of the refinement and separation, are as follows.

* [Sizes and geometry](../../Lean/FiniteLevel/JetPairScales.lean) satisfy $2x_{i+1}\le x_i$, $x_i=zF_i$, $\sigma_i\ge c x_i$, a cutoff width at least $\delta$, and $w_{i,b}\le K F_i x_i^3$ for each of the two marks.
* [The inherited field](../../Lean/FiniteLevel/JetMeanScales.lean) has weight at most $B_0 F_i x_i^3$ for $x_i\le1$ and $B_0 F_i x_i^6 e^{-2cx_i}$ for $x_i>1$.
* [The transfer](../../Lean/FiniteLevel/JetTransport.lean) supplies the signed comparison estimates for the two laws and the rejected configurations. It agrees exactly on flat coarse outputs. The centered input and its coarse extension are bounded everywhere by $b_i\le U F_i^m\min(1,x_i^3)$ with a fixed exponent $m$ here unrelated to the separation index. The error of replacing the unrestricted transfer is at most $5b_i e^{-\lambda_i F_i}$ with $\lambda_i\ge\lambda>0$.
* At the stop, $F_i$ and the normalized absolute mass are bounded. The product of the two individual conditional expectations at the identity is bounded by a constant times $z^3$.

In particular, a ladder for partition functions alone does not supply these data. The centered field on entry is the previously connected field minus its value at the identity, plus the product of the two current marks. The [one-step identity](../../Lean/FiniteLevel/JetMixed.lean) extracts the fresh covariance and the change in the inherited mean. This subtraction permits the coarse contribution to telescope without dropping constants.

To see why the powers work, the direct remainder is bounded by a constant times $z^2 x_i^4 e^{-cx_i}$. The inherited remainder is bounded by a constant times $z^2 x_i e^{-cx_i}$ after weakening the decay for $x_i>1$. The [geometric summation](../../Lean/FiniteLevel/JetScaleSum.lean) uses differences of $x/(1+x)$ and bounds the sums uniformly in the number of steps. [The rejected part](../../Lean/FiniteLevel/JetLeakage.lean) and the stop cost contribute order $z^3$.

### What can be reused from the fixed-torus proof

The [stationary plaquette estimate](PLAQUETTES.md#the-local-result) explains the target weight $F x^3$. Let $b$ be the total dilation from the original fine mesh to a coarser mesh, so $F=\beta/b$ and $x=d/(ba)$. Each clover leaf difference on the stationary lift is of order $b^{-2}$. For the quadratic insertion the powers combine as

```math
\beta(d/a)^3 b^{-4}=F x^3.
```

This counts the deterministic part of the insertion. The [conditional corrections](../../Lean/FiniteLevel/JetCarryPrices.lean) and [reference constants](../../Lean/FiniteLevel/JetCarryBack.lean) also enter the full estimate.

The [existing product estimate](PACKETS.md#verified-summation) bounds the error when replacing a conditional product by a product of conditional means. It exploits separation. Near $x=1$ that difference contains part of the signal itself. [The new construction](PROPAGATION.md#from-two-clovers-to-three-fields) keeps this difference as a function of the coarse field, subtracts its value at the identity and controls its analytic size under subsequent integrations.

### What follows from those hypotheses

At each step let $G_i$ be the sum of the principal parts and $A_i$ the two corrections. [The chart identities](../../Lean/FiniteLevel/JetChartFormula.lean) use the normalized, conditioned product Gaussian. For one insertion let $f=(f_0,f_1,f_2)$ be its components of grades 2, 3 and 4. Write $S_2=U_2+U_1^2/2$. The principal and correction for its mean are

```math
E[f_0],\qquad
\mathcal R(f)=E[f_2+U_1 f_1+S_2 f_0]-E[S_2]E[f_0].
```

For two insertions $f,h$ use their product truncated at the same relative order. The connected terms are

```math
\mathrm{Cov}(f_0,h_0),\qquad
\mathcal R(fh)-E[f_0]\mathcal R(h)-\mathcal R(f)E[h_0].
```

Products are bilinear, without complex conjugation. Restore the corresponding analytic weights in $G_i,A_i$. For **any** compatible choice of rows, [`History.comparison`](../../Lean/FiniteLevel/JetExpansion.lean) proves

```math
\left|Z-\sum_i(G_i+A_i)\right|\le C_H z^2+C_R z^3.
```

$C_H$ and $C_R$ are `Controls.high` and `Controls.rough`. This conclusion uses no proposed value of the odd signal. It allows order-$z$ effects both from the principal terms, which involve the transported complex fields, and from the explicit corrections.

## Reducing the parity test to a finite band

The conditional argument in this section uses an additional [local projection](../../Lean/FiniteLevel/JetProjection.lean) to exploit small imaginary parts. The auxiliary expansion must reproduce the five incoming functions $U_1,U_2,Y_2,Y_3,Y_4$ pointwise for each chart. Its row, support and separation estimates must hold. Deleting specified letters must make the retained $U_1$ and the three marked fields real. Each deleted letter has coefficient bounded by $R/F_i$ after the spatial weight has been applied. The retained $U_2$ may be complex. This is an assumption on the input coefficients of the expansion. Proving it for the physical flow remains open.

Write $f,h$ for the retained real quadratic marks, $u,v$ for the imaginary parts of the full quadratic marks, and $A$ for the imaginary part of the retained $U_2$. The [linear odd terms](../../Lean/FiniteLevel/JetOddError.lean), with weights suppressed, are

```math
E[u]+\mathrm{Cov}(A,f),\qquad
\mathrm{Cov}(f,v)+\mathrm{Cov}(h,u)+\kappa(A,f,h).
```

The first expression is for the inherited mark. The second is for the pair. The [deletion estimate](../../Lean/FiniteLevel/JetDeletePair.lean) preserves the spatial gain. With $\xi=R/F_i$ the additional direct error before restoring mark weights is at most $e^{-\sigma_i}(\xi T_6+\xi^2T_4)$, and the corresponding inherited error is at most $\xi T_4$.

Write $B_I$ for the weighted sum of these terms over $I$. Given the history and projections, [the full odd error](../../Lean/FiniteLevel/JetOddSum.lean) is at most $C_Oz^2+C_Rz^3$ for $\mathrm{Im}\, Z-B_{\mathrm{all}}$, with $C_O=(1+R\delta^2+(R\delta^2)^2)C_H$. For $0<\alpha<1$ retain only $I=\{i:\alpha\le x_i\le1/\alpha\}$. [The finite-band estimate](../../Lean/Observables/ParityBand.lean) is

```math
\left|W_{m,j}^{\mathrm{full}}-\frac{B_I}{d}\right|
\le C_O(g/4)^2 d+C_R(g/4)^3d^2+C_{\mathrm{out}}\alpha(g/4).
```

Choose the controls and $R$ first. Choose $\alpha$ so that the last term is at most $\eta_g/4$, where $M_{m,j}=6E_jB_j\le-2\eta_g<0$ is the [finite Gaussian reference](PARITY.md#the-remaining-signed-estimate). Then choose $d$ small enough that the first two terms sum to at most $\eta_g/4$. The remaining sufficient comparison is

```math
B_I\le d\,(M_{m,j}+\eta_g).
```

If this holds on arbitrarily fine admissible grids at that fixed separation, $d^5P_1(d)\le-\eta_g/2$. [`fixed_band`](../../Lean/Observables/ParityFixedBand.lean) packages the result for arbitrarily large separation indices $m$, with the mesh limit taken first at each $m$. The number of retained scales is at most $N$ whenever $2^N\alpha^2>1$.

The Wilson second variation measured above is for displaced links in the **first** blocking chart. The [all-scale proof](PROPAGATION.md#what-remains-at-each-retained-scale) recovers the phase from each incoming law and controls the differences from real reference fields without assuming a local projection. Identifying the combined odd response with the transverse comparison to within its sign margin is still a research problem. The normalization of the effective level, universality across regulators and an infinite-volume mass gap do not follow from this test.

## A complete first-step example

This example combines [the signed start](../../Lean/Observables/ParityStartResult.lean), [the interacting remainder](../../Lean/Observables/ParityWilsonLayer.lean) and [the measured kernel](../../Lean/Observables/ParityWilsonUniform.lean) on the **same** grids. The last two inequalities refer to the same chart. The output is a statement about one conditional increment, with the quartic and drift terms still present. The proof specializes the tolerance in `first_step` to one because it needs only existence of the initial data.

```lean
import YMCS

set_option autoImplicit false
open Filter
open scoped Topology Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum.Slice.Continuation
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible Bare

theorem measured_start {τ g : ℝ} (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1),
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∃ᶠ m : ℕ+ in atTop,
    ∃ᶠ j : ℕ in atTop, ∃ (s : PairStep 1) (v : FirstRows s) (T : CoreForm s.E s.p.t 0),
      started S (clusterSample m j hL g) (meshRatio l j) s ∧
      |s.value.im - s.weight * (matrixCumulant v T + quarticAndDrift v)| ≤
        initialPrice S (running (L:=L) m g) (meshRatio l j) 2 ∧
      ∀ i, s.output^2 * (∑ j, |measuredEntry s T (i,0) (j,0) - scalarEntry s T i j| *
        matrixWeight s i j) ≤ (34/3)/(24*S.setup.ε)^4 := by
  obtain ⟨l,S,_,p⟩ := first_step ht hg
  refine ⟨l,S,?_⟩
  filter_upwards [p] with L q hL
  refine (q hL).mono (fun m r => (r 1 zero_lt_one).mono ?_)
  rintro j ⟨s,h,x,v,_⟩
  obtain ⟨T,_,_,e⟩ := initial_wilson S h x v
  rw [matrix_cumulant v T h.2.1] at e
  refine ⟨s,v,T,h,e,fun i => ?_⟩
  rw [← h.2.2.2.1]
  exact (uniform_matrix v T h.2.1 i).2

#print axioms measured_start
end YMCS.Torus.ParityClover.Grid
```
