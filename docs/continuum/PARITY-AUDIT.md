# Checking the inputs to the fixed-cube parity proof

An independent reader rederived the [paper estimates](PARITY-PROOF.md) and [coefficient](ODD-COEFFICIENT.md) on 31 December 2026. That review covered selected standalone files. The reader could not inspect the underlying library or run a build. Sections 1–3 trace the inputs against the branch at `ff8d70a`. Section 4 records how the subsequent Lean proof addresses each review point. Section 5 checks the conclusion directly on the bare integral. These additions are the authors’ checks.

## 1. Why the signed comparison can be used

The starting theorem [`fixed_cube_gaussian`](../../Lean/Observables/ParityScalarCompare.lean#L67) takes **only** $\tau>0$ and $g>0$. There are an odd $\ell\ge32$, a scheme $S$ at level one, a rule $\mathcal R$, and three positive constants for the covariance bounds in Section 2 below. For every sufficiently small positive $L$, and then every sufficiently large positive integer $v$, there are controls $P$ with the required histories and the signed comparison. The controls precede *all* accuracies. The letter $k$ in the Lean definition of the comparison is the second history length, written $r$ in the paper. It is unrelated to the level.

Here is the content of the comparison after expanding [`omittedValues`, `oddDifference` and `gaussianComparison`](../../Lean/Observables/ParityScalarCompare.lean#L26). For each $\varepsilon>0$ take $b,n,r,u,w$ successively sufficiently large, with later thresholds free to depend on earlier choices. Let $\mathcal H$ be the family of aligned histories at these $u,w$ with a choice of path and compatible readings. Then
$$
 \mathcal H\ne\varnothing,\qquad
 \forall h\in\mathcal H,\qquad
 \left|d_u^5P_1(d_u)-G_{\mathrm{cen}}(u,w)
       +\sum_{j\notin I,\,j<m}D_j+D_m
       +\sum_{j\in I}M_{j,n}+\sum_{j\in I}E_{j,r,n}\right|<\varepsilon .
$$
Here $m=u+w$, $I=[w-b,w+b)\cap[0,m)$, and all four terms use the **same** $h$. The half-open interval is [`middle`](../../Lean/Observables/ParityShadeIndices.lean#L35). The three definitions [`complement`](../../Lean/Observables/ParityJointBand.lean#L28), [`gaussianRemainder`](../../Lean/Observables/ParityTraceBand.lean#L47) and [`freeRemainder`](../../Lean/Observables/ParityFieldBand.lean#L43) add these terms, all with plus signs. Section 3 spells out the four quantities separately. The expression $d^5P_1$ is [`continuumOdd`](../../Lean/Observables/ParityShadeLimit.lean#L22). It uses the actual continuum correlation at the same separation for every $w$.

### Where the earlier estimates at the scale of the signal went

* [`fixed_cube_transport`](../../Lean/Observables/ParityScalarCube.lean#L26) starts with `full_spatial_histories` and the signed integral estimate. It takes the exterior bound small by increasing $b$, then successively applies `reduce_pair`, `reduce_phase`, `reduce_singles` and `reduce_old_triple`. This gives the local scalar comparison with a positive tolerance for the remaining inequalities.
* The old mixed terms can contribute at the scale of the signal. The proof retains their additional Gaussian covariance $E$ explicitly in the remainder. The corrected [one-step majorant](../../Lean/Observables/ParityScalarFormula.lean#L28), at fixed relative scale $x>0$ and $z=gd/4$, has the form
$$
 z B(x,r)+2(K+I_x)^2(D_{\mathrm{odd}}+H_{\mathrm{odd}})(\ell x)^3\ell^{-r}.
$$
Here $I_x$ denotes the mark impulse in the cited formula. All other fixed parameters are suppressed. $B$ need not be bounded as $r\to\infty$. By [`majorant_zero` and `small_step`](../../Lean/Observables/ParityScalarLimit.lean#L28), choose $r$ first for the second term, then increase $u$ to control the term in $z$ and the cutoff threshold. [`price_window`](../../Lean/Observables/ParityScalarWindow.lean#L40) makes this uniform over the relevant finite set of scales, including the earlier steps, independently of the mesh.
* [`pricedWilson.centered`](../../Lean/Observables/ParityScalarCompare.lean#L44) uses half the tolerance for the comparison with the Gaussian Wilson term and half for the regulator limit to the centered term. It also extracts an actual shared history. This yields (1) before any assertion concerning the size of the Gaussian remainder. There is no use of `Integrated` or `pointwise` in this step.

### How the two older mixed terms enter

We record the step estimates used to reach the scalar bound. These are results from the signed theory in the library. They concern the quadratic coefficient **after normalization** of a conditional integral. Fix a retained direction $A$ of angular norm at most one. At step $i$, let $L_i A$ be the deterministic lift and let $\xi$ be the high Gaussian noise. For quadratic functions write
$$
 \Delta P(f,h)=
 \mathrm{Cov}(f(L_i A+\xi),h(L_i A+\xi))-
 \mathrm{Cov}(f(\xi),h(\xi)).
$$
Only the two linear parts in $\xi$ survive this subtraction. If $\mathcal B_f(a,b)=f(a+b)-f(a)-f(b)+f(0)$, they give
$\mathbb E[\mathcal B_f(L_i A,\xi)\mathcal B_h(L_i A,\xi)]$ by centering and vanishing odd moments. Thus constants in either argument are irrelevant.

Let $X,Y$ be the two unweighted clover forms at the step, $V,W$ the Gaussian phase–clover entries with $X,Y$ respectively, and $V_s,W_s$ the corresponding signed coefficients including their mark factors. Denote by $P_X,P_Y$ the weighted Gaussian entries from $i-r$, transported to $i$ by deterministic lifts and centered at zero. The [history estimate](../../Lean/Observables/ParityFieldHistory.lean) controls the quadratic parts of
$$
 V_s-\alpha V+P_X,\qquad W_s-\alpha W+P_Y
$$
by $C_r z x_i^2+C x_i^3\ell^{-r}$ in angular norm. Here $\alpha=\beta R^3$, $z=gd/4$, $x_i=zF_i=2\ell^{w-i-1}$ and $F_i$ is the output inverse coupling. By [bilinearity](../../Lean/Observables/ParityFieldInsertion.lean), applying this estimate to the actual mixed covariances adds
$$
 E_i(A)=\alpha\big[\Delta P(X,P_Y)+\Delta P(Y,P_X)\big]
$$
to the signed response minus its Gaussian counterpart. This explains the plus sign on the [correction](../../Lean/Observables/ParityFieldHalf.lean). It also explains why there is no third term for an old real $XY$ pair. Its [separate estimate](../../Lean/Observables/ParityFieldPair.lean) already decays at fixed $x_i$.

The [signed expansion](../../Lean/Observables/ParityMomentFormula.lean) accounts for the normalizing denominator. At fixed $x_i$ the [third cumulant difference](../../Lean/Observables/ParityFieldRate.lean) and [variance loss](../../Lean/Observables/ParityFieldCost.lean) cost $O_{x_i}(1/F_i)$. The [cutoff error](../../Lean/Observables/ParityScalarLoss.lean) is bounded by $C_{x_i}\beta_i^{15}e^{-c\beta_i}$, where $\beta_i=\ell F_i$. This is $O_{x_i}(1/\beta_i)$ since $\sup_{s>0}s^{16}e^{-cs}<\infty$. Thus $1/F_i=z/x_i$ leaves only the term proportional to $\ell^{-r}$ at $z=0$. At fixed $b,n$, the steps $w-b\le j<w+b$ and $j-n\le i<j$ use a finite set of $x_i$ independent of $u,w$. Taking $r$ first and then $u$ controls every corrected step to within any $\delta>0$. [Transport](../../Lean/Observables/ParityFieldThrough.lean) and [integration](../../Lean/Observables/ParityFieldTrace.lean) cost at most $C_{b,n}\delta$ in the band. This is why the tolerance can be set before the second history length.

## 2. The exact covariance statement and index convention

[`CurlBounds`](../../Lean/Observables/ParityTailGrid.lean#L36) quantifies over all aligned histories of the chosen scheme, all paths, **all** choices of cores, and every pair of microscopic face indices $f,f'$. Write $x,x'$ for their base sites and $s_j=\ell^j$. The two inequalities are
$$
 |C_j(f,f')|\le A s_j^{-3}\exp(-c\,{\mathrm{dist}}(x,x')/s_j),\quad 0\le j<m,\qquad
 |C_m(f,f')|\le {\mathrm{stopCost}}(16v,\tau,C)\, s_m^{-3}.
$$
The last factor is the price of the cubical stopping grid, with side $16v$ in all three directions. The intermediate lemma `curl_bounds` requires a price for a level-zero comparison. [`choose_spatial_rule`](../../Lean/Observables/ParityTailChoice.lean#L20) obtains the price and the level-one scheme by taking the **same** odd block size above both thresholds. [The transport argument](GAUSSIAN-TAIL.md#the-covariance-bounds-in-lean) uses the linear lifts at identity and a bound for their entire composition. The terminal section is used modulo its zero-curvature directions. Section 1 uses the very scheme carrying these estimates.

The ordered index $(((x,i),c),j)$ has path component
$$
 A_i^c(x)+A_j^c(x+e_i)-A_i^c(x+e_j)-A_j^c(x).
$$
Compare [`diff`](../../Lean/Regulator/ReferenceCurl.lean#L61), [`curl`](../../Lean/Regulator/SignedLeg.lean#L47) and [`face`](../../Lean/FiniteLevel/CurlPetal.lean#L25). Exchanging $i,j$ at the same $x$ negates this expression, including on a seam. For the linear restriction $J$ to $i<j$, a covariance becomes $JCJ^{\mathsf T}$ and a single-orientation form $U$ acts on the full coordinates as $J^{\mathsf T} U J$. Inserting these equations into any cyclic trace contracts adjacent $J,C,J^{\mathsf T}$ exactly once. Extending the form by zero therefore requires no factor of two. Using the adjoint of the full ordered curl to invert it would instead require a factor $1/2$. Also [`flat_right`](../../Lean/FiniteLevel/ParityWilsonCurl.lean#L55) gives $D^2{\mathrm{odd}}(0)[u,f]=0$ for **arbitrary** $u$ whenever $f$ is flat. This kills cross terms as required in the kernel proof.

### Where the power of the scale comes from

Write $D_x$ for one oriented curl in one color, $P_j$ for the product of minimizing lifts to microscopic links, $o_j(x)$ for the coarse address of $x$ and $z_a$ for the base site of a link coordinate $a$. The [composite row estimate](../../Lean/FiniteLevel/PureCompose.lean) is
$$
 \sum_a |(D_x P_j)_a| e^{\sigma\,{\mathrm{dist}}(o_j(x),z_a)}
       \le C s_j^{-2}.
$$
Its constant is uniform in the length of the product. In the [induction](../../Lean/FiniteLevel/PureChain.lean), a first difference of the curl gains a further factor $2^{-j}$. The errors it contributes to the curl estimate are summable. The [lift identification](../../Lean/Observables/ParityTailLinear.lean) and [frame changes](../../Lean/Observables/ParityTailHistory.lean) show that this product consists of admissible tangent maps at the trivial configuration.

For $j<m$, the [high Gaussian columns](../../Lean/Observables/ParityTailPulse.lean) satisfy, for a fixed $\mu>0$ and a free coordinate $\lambda$,
$$
 |D_x P_j B_{j,\lambda}|
 \le C s_j^{-2} F_j^{-1/2}e^{-\mu\,{\mathrm{dist}}(o_j(x),z_\lambda)} .
$$
The covariance is $\beta$ times the sum of products of two such columns. Keep half the exponential for the distance between the two coarse addresses and use the other half for the [uniformly summable tail](../../Lean/Observables/ParityTailGram.lean) in $\lambda$. Address rounding gives
$\mathrm{dist}(o_j(x),o_j(y))\ge\mathrm{dist}(x,y)/s_j-12$.
The [scale identity](../../Lean/Observables/ParityTailScale.lean) $\beta/F_j=\ell s_j$ turns $s_j^{-4}$ into $\ell s_j^{-3}$. Absorb $\ell$ and $e^{6\mu}$ in the constant. This gives the [high bound](../../Lean/Observables/ParityTailCovariance.lean) with $c=\mu/2$.

At the last step write $E(A)$ for the sum of squared curls with one orientation per plane. The terminal section can have a large null component. The [energy comparison](../../Lean/Regulator/WilsonComparison.lean) along the [Schur sequence](../../Lean/Observables/ParityTailOrbit.lean) gives $c_\tau\beta_m E(A)\le Q_m(A)=1$ for a terminal unit column. On the fixed grid of side $16v$, apply a fixed linear right inverse $J$ on the range of the Wilson feature map to the feature of $A$. This produces a [representative](../../Lean/Observables/ParityTailSection.lean) with
$$
 \beta_m\|A_{\mathrm{rep}}\|_\infty^2\le \|J\|^2/c_\tau.
$$
The difference has zero curl. [Zero energy](../../Lean/Observables/ParityTailNull.lean) forces both the fine energy and the penalty at a minimizing lift to vanish. Thus the difference [remains flat](../../Lean/Observables/ParityTailFlat.lean) all the way to the microscopic grid. Apply the row bound to the representative, using $\beta/\beta_m=s_m$. The number of columns is bounded by the feature space dimension on the fixed grid. This gives $C_v s_m^{-3}$ for the [terminal covariance](../../Lean/Observables/ParityTailTerminal.lean), uniformly in $u,w$.

## 3. Four integrals in the same microscopic variables

We give a second way to audit the generating function calculation. It keeps the powers of the physical scale outside the Gaussian identities. At a high input $i$ let $Z_i$ be the centered noise in its original coordinates and $L_i$ the deterministic minimizing lift. The law at output $a$ integrates $L_i a+Z_i$. Put $p_i=\sqrt\beta D P_i$ as in the paper, $\xi_i=p_i Z_i$, $C_i=\mathbb E \xi_i\xi_i^{\mathsf T}$, $S_i=\sum_{h<i}C_h$. At the terminal input use the terminal section. All real spaces are finite-dimensional. The [expanded statement and physical scale conversion](../../Lean/Matching/PathInputs.lean) are checked separately in Lean.

* [`localState`](../../Lean/Observables/ParityJointSteps.lean#L42) transfers the state carried **before** $i$. [`carried_next`](../../Lean/Observables/ParitySchurList.lean#L41) produces the next input by a single `advance`. Frame equalities in [`transfer`](../../Lean/Observables/ParitySchurRead.lean#L29) and [`pullLinear`](../../Lean/Observables/ParityEarlyLift.lean#L33) do not change units.
* [`common_input` and `common_stage`](../../Lean/Matching/CommonCurl.lean#L63) give $p_i\,{\mathrm{back}}_{ij}=p_j$ and $p_i(L_i a+Z_i)=p_{i+1}a+\xi_i$. The [high](../../Lean/Matching/CommonCurl.lean#L120) and [terminal](../../Lean/Matching/CommonCurl.lean#L161) identities apply the **same** $\beta$ to raw second moments. This is [the initial scale](../../Lean/Observables/ParitySchurSite.lean#L71). It is independent of the stage index.
* For a symmetric matrix $B$ write $Q_B(z)=z^{\mathsf T}Bz$. Let $P(B,D;C)=2(BCD+DCB)$ and $Z(K,X,Y;C)=4\sum_{\sigma}M_{\sigma(1)}C M_{\sigma(2)}C M_{\sigma(3)}$ for the six permutations of $K,X,Y$. These are `pair` and `tree` in [WickMatrices](../../Lean/Matching/WickMatrices.lean).

### A direct induction on the quadratic parts

For a centered Gaussian $\xi$ of covariance $C$ and a deterministic $z$, write each shifted form as its value at $z$, plus $2z^{\mathsf T}B\xi$, plus $Q_B(\xi)$. Its mean changes by $\mathrm{tr}(BC)$. The second and third cumulants are
$$
\begin{aligned}
 \kappa_2(Q_B,Q_D)&=2\mathrm{tr}(BCDC)+Q_{P(B,D;C)}(z),\\
 \kappa_3(Q_K,Q_X,Q_Y)&=8\mathrm{tr}(KCXCYC)+Q_{Z(K,X,Y;C)}(z).
\end{aligned}
$$
On the left all forms have argument $z+\xi$. Odd products vanish. For the third cumulant with two linear terms and one centered quadratic, the two cross pairings give $8z^{\mathsf T}BCDC E z$ with $D$ the middle form and $B,E$ the two others. Each of the three middle choices produces the two reverse orderings in $Z$. The terms independent of $z$ are the centered Wick traces. No inverse of $C$ is used.

Immediately before $i$, the following table suffices even when the means of the single fields and the two mixed fields are not known.
$$
\begin{array}{c|c}
\text{field} & \text{difference from its value at zero, at }z=p_i a\\ \hline
H,X,Y & \beta^{-1} Q_B(z),\quad B=K,X,Y\\
HX,HY,XY & \beta^{-2} Q_{P(B,D;S_i)}(z),\quad (B,D)=(K,X),(K,Y),(X,Y)\\
HXY & \beta^{-3} Q_{Z(K,X,Y;S_i)}(z).
\end{array}
$$
In addition $XY(0)=HXY(0)=0$. This holds at the bare input. [`advance`](../../Lean/FiniteLevel/ParityGaussianCarry.lean#L83) propagates each pair by its old mean plus its new covariance. Its quadratic part updates by `pair_step`. For the triple, the old triple contributes $Z(S_i)$, the fresh third cumulant contributes $Z(C_i)$ and the three mixed covariances contribute $P(B,P(D,E;S_i);C_i)$ for cyclic $(B,D,E)$. Their sum is exactly $Z(S_i+C_i)$ by `tree_step`. Removing the new values at zero in the $XY,HXY$ slots gives the two zero conditions again. All additive constants in the other slots drop out of the covariance and third cumulant. At the terminal step only the value at zero is required.

### Where each physical factor enters

Write $\alpha=\beta R^3$ for [`markScale`](../../Lean/Observables/ParityReferenceGrid.lean#L27). Let $A=C_j$. Each row below reduces to the named raw trace in [`Integrated`](../../Lean/Matching/WickClosure.lean#L85) multiplied by the same $\alpha^2/(d\beta^3)=gR^5/4$.

| Term | Input and operation | Raw trace |
| --- | --- | --- |
| $D_j$ | [`physicalFree`](../../Lean/Observables/ParityJointSum.lean#L34) applies `physicalScale` $=\alpha^2/d$ to [`schur_step`](../../Lean/Observables/ParityJointSteps.lean#L55), the response at zero. It includes all three single–pair covariances. | `rawMoment` with $S_j,A$ |
| $D_m$ | [`terminalCoeff`](../../Lean/Observables/ParitySchurSum.lean#L34) uses the same scale on [`boundary`](../../Lean/Observables/ParitySchurList.lean#L86), after all $m$ high updates. | `rawMoment` with $S_m,C_m$ |
| $M_{j,n}$ | [`memoryValue`](../../Lean/Observables/ParityTraceValue.lean#L48) integrates [`gaussianOld`](../../Lean/Observables/ParityTraceEntry.lean#L48) and divides by $d$. Its triple difference has prefactor $\alpha^2$. The remaining two terms each carry $\alpha$ from [`comparable`](../../Lean/Observables/ParityReferenceCancel.lean#L28) and $\alpha$ from [`inheritedFree`](../../Lean/Observables/ParityEarlySigned.lean#L48). | `oldMoment` with $S_{j-n},A$ |
| $E_{j,r,n}$ | [`extraValue`](../../Lean/Observables/ParityFieldTrace.lean#L46) divides the integrated `through` by $d$. At step $i$, [`priorGaussian`](../../Lean/Observables/ParityFieldPast.lean#L40) supplies $\alpha$, and [`oldPair`](../../Lean/Observables/ParityFieldHalf.lean#L76) supplies $\alpha$. | Sum of `addedMoment` with $S_{i-r},A,C_i$ over $j-n\le i<j$ |

For $M$, one clover is centered under the current law and the other factor uses a difference from zero. Thus their expectation is exactly a covariance. There is no $H$ paired with the old $XY$ here. For $E$, [`atPair`](../../Lean/Observables/ParityFieldHalf.lean#L65) subtracts the covariance at zero background, leaving $Q_{P(X,P(K,Y;S_{i-r});C_i)}$ and its exchanged partner. [`through`](../../Lean/Observables/ParityFieldRoll.lean#L28) adds the term at $j-1$ and calls itself with lengths $n-1,j-1$ on the deterministic retreat. Its argument for the new term is on the **output** of $j-1$, so no Gaussian is counted twice. Induction gives exactly the displayed half-open interval. For $j\in I$, $w\ge b+n+r$ ensures $j\ge n+r$. No truncated subtraction changes the indices. When $n=0$ the sum is empty. When $r=0$ the prior is $S_i$, still excluding $C_i$. Since $u\ge b$, the terminal label $m$ is always outside $I$.

## 4. Resolution of the review points

The mathematical conclusion now has two short entry points. [physical_signature](../../Lean/Matching/PhysicalParity.lean) specifies the complex continuum correlation itself. [fixed_cube_coefficient](../../Lean/Matching/ContinuumSignature.lean) gives the imaginary part, signs and comparison with the centered model on the same sequence. Each takes $g>0$ as its only hypothesis.

| Review question | Where the proof answers it |
| --- | --- |
| Are the signed estimate and high and terminal curl bounds available together? | [signed_inputs](../../Lean/Matching/PathInputs.lean) expands both on the same choice of scheme and rule. [fixed_cube_spatial](../../Lean/Matching/SpatialSignature.lean) takes them from a single application of [fixed_cube_gaussian](../../Lean/Observables/ParityScalarCompare.lean). |
| Does the Gaussian algebra apply to the actual conditional integrals? | [WickHistory](../../Lean/Matching/WickHistory.lean) identifies the input and terminal laws. [WickMemory](../../Lean/Matching/WickMemory.lean) and [WickRoll](../../Lean/Matching/WickRoll.lean) handle the older terms. [actual_integrals](../../Lean/Matching/BareHistory.lean) gives all four with the same microscopic matrices. |
| Does restricting to one orientation lose a factor of two? | [OrderedCurl](../../Lean/Matching/OrderedCurl.lean) reads only $i<j$, inserting the signed reversal as needed. [CloverMatrix](../../Lean/Matching/CloverMatrix.lean) fixes the orientation of the shear. [CurlSection](../../Lean/Matching/CurlSection.lean) reconstructs links modulo flat fields. [WilsonMatrix](../../Lean/Matching/WilsonMatrix.lean) shows that unused face columns vanish. |
| Are the spatial bounds proved for that particular representation? | [WilsonRegularity](../../Lean/Matching/WilsonRegularity.lean) chooses the Green section, and [WilsonSpatial](../../Lean/Matching/WilsonSpatial.lean) applies the bounds on exactly the same history and section. The subtractions preceding (9) use a separate zero sum at each scale and internal index. |
| Is the numerical result conditional on a degree or a Fourier limit? | [WilsonSlopeValue](../../Lean/Matching/WilsonSlopeValue.lean) evaluates the integral and [CenteredValue](../../Lean/Matching/CenteredValue.lean) proves the joint centered limit. The strict signs in [ContinuumParity](../../Lean/Matching/ContinuumParity.lean) need neither calculation. |
| Which parts have been replayed? | See the [verification record](MATCHING-VERIFICATION.md) for the integrated library checks, their exclusions and the earlier standalone runs. |

The geometric exponent is **at least** $\min(b,n,r)$. Equality occurs, for example, when $b=n=r=1$, $u=2$, $w=4$ and $(a,c,e)=(4,5,5)$. The [sum over shifted distances](PARITY-PROOF.md#which-triples-occur-and-how-to-sum-them) proves that the weak inequality suffices. In fact, with $h=\max(c,e)$ and these labels we have $2|a-w|+|h-w|+|c-e|=1$. The [finite regression](../../Tests/Finite/check_gaussian_tail.py) includes this boundary, and [scale_sum](../../Lean/Observables/ParityScalarSum.lean#L194) gives the general bound.

## 5. Direct check on the bare determinant integral

The [additional Lean test](../../Lean/Matching/BareRatioCheck.lean) states the result without `Continuum.correlation`, `mixed`, `leadingMatch` or any Gaussian hypothesis in its conclusion. At level one put $m=v\ell^u$, $N=16m(j+1)$, $a=L/N$ and $\beta=4/(ag)$. The two sites have time coordinates $j+1$ and $N-(j+1)$ on the mesh and zero spatial coordinates. Their separation is exactly $d_u=L/(8m)$. Let
$$
 I_{u,j}=\int e^{-S_W(U)}\,\mathrm{Im}\det D(U)\,
           Y_{00}(U,x)\,Y_{01}(U,y)\,dU .
$$
Here $Y_{ij}=\frac{\beta}{2}\mathrm{tr}(B_i^{\mathrm{clover}} B_j^{\mathrm{clover}})$ is the [lattice quadratic](../../Lean/Regulator/TorusObservables.lean#L68) before reference subtraction and division by $a^3$. As in the [bare integral](../../Lean/Observables/ParityIntegral.lean#L20), $S_W=\beta W(U)$ and $D=D_W$ in the [regulator convention](../../Lean/Regulator/TorusRegulator.lean#L127). For the same choices of $L,v,\ell$ as in the coefficient theorem, for every $\varepsilon>0$, for all sufficiently large $u$ and then for all sufficiently large $j$,
$$
 (\mathrm{Re} Z_{u,j})a^6>0,\qquad
 \left| d_u^5\frac{I_{u,j}}{(\mathrm{Re} Z_{u,j})a^6}
       +\frac{3g}{32\pi^3}\right|<\varepsilon .
$$
The denominator is the actual signed partition function, real and strictly positive, times the two normalization powers of the lattice fields. The shear one-point function vanishes, so the two [reference subtractions cancel](../../Lean/Observables/ParityIntegral.lean#L33). The [exact finite identity](../../Lean/Observables/ParityIntegral.lean#L73) uses the imaginary part of the determinant directly. [scaled_limit](../../Lean/Observables/ParityGrid.lean#L118) takes $j\to\infty$ at each fixed $u$. Combining that limit with [fixed_cube_coefficient](../../Lean/Matching/ContinuumSignature.lean) costs two errors of at most $\varepsilon/2$. In particular the mesh index $j$ need not follow a block-power sequence. Its threshold can depend on $u$.
