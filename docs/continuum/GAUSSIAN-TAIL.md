# The Gaussian remainder by contraction scale

**31 December 2026.** The [paper proof](PARITY-PROOF.md) assembles the argument for the continuum pair. This note gives the contraction bookkeeping and details of the curl bounds. Lean proves the high and terminal curl covariance bounds, exact spatial cancellation at every scale, [the signed scalar tests](FIELD-MATCHING.md#proof-of-the-scalar-tests), the [matrix algebra](../../Lean/Matching/WickMatrices.lean), the [partition](../../Lean/Matching/WickPartition.lean), the [weighted convolution inequality](../../Lean/Matching/CurlConvolution.lean) and the [geometric summation](../../Lean/Observables/ParityScalarSum.lean). [BareHistory](../../Lean/Matching/BareHistory.lean) and [WilsonSpatial](../../Lean/Matching/WilsonSpatial.lean) supply the hypotheses of [WickClosure](../../Lean/Matching/WickClosure.lean) using [the Wilson kernel estimate](../../Lean/Matching/WilsonRegularity.lean). [ContinuumParity](../../Lean/Matching/ContinuumParity.lean) proves matching and the strict signs for positive coupling.

Write $R=d/a=2\ell^w$, $m=u+w$, $N=16v\ell^m$ for the side in lattice sites, $s_j=\ell^j$. Number the high integrations $0,\ldots,m-1$ from fine to coarse and give the terminal Gaussian the label $m$. Constants for the high integrations must be independent of $L,v,b,n,r,u,w$ and the path, with the scheme fixed. A constant depending on $v$ is allowed for terms containing label $m$, since $u$ tends to infinity afterwards.

## A finite partition of the Wick sum

Use the independent noises of [Schur reconstruction](../../Lean/FiniteLevel/SchurSequence.lean). Pull each noise up to the original grid by the intervening linear minimizing lifts. Let $C_j$ denote its covariance **in plaquette curls**, including the microscopic $\sqrt\beta$ on each leg. In Lean these are the normalized finite Gram matrices [highCov](../../Lean/Observables/ParityTailScale.lean) and [endCov](../../Lean/Observables/ParityTailTerminal.lean). [CommonCurl](../../Lean/Matching/CommonCurl.lean) identifies the covariances with actual moments. The direct induction in [the proof](PARITY-PROOF.md#the-induction-invariant) assigns each contraction to one such matrix without requiring a separate identification of their sum. For each individual matrix Lean proves [high-scale](../../Lean/Observables/ParityTailCancel.lean) and [terminal](../../Lean/Observables/ParityTailTerminal.lean) cancellation,
$\sum_z C_j(x,z)=0$ separately in each plaquette orientation and color, since a periodic curl sums to zero for each sample. The individual covariances need not be translation invariant.

Use real symmetric matrices for quadratic forms $Q(z)=z^\mathsf{T}Qz$. The matrices $X,Y$ of the two stripped clovers have bounded entries and support within a bounded distance of their centers $x,y$. Let $K$ represent the quadratic Wilson phase on curls, as constructed below. With $(a,c,e)$ labeling the edges $XY,HX,HY$, respectively, the summand is

$$
 W(a,c,e)=\frac{gR^5}{4}\,8\mathrm{tr}(K C_c X C_a Y C_e).
$$

The overall factor follows from [state normalization](../../Lean/Observables/ParityStateScale.lean). Wick's rule leaves only the triangle after connected subtraction. The eight choices of legs agree by the symmetry of the three forms and of each covariance. Labels attach to the edges by their endpoints. Equal labels require no change of multiplicity.

Order the three labels as $k\le i\le j$. The partition of the [remainder with two lengths](../../Lean/Observables/ParityFieldBand.lean) is the sum of $W$ over the following **disjoint** cases. Write $I=[w-b,w+b)$, and take $u\ge b$, $w\ge b+n+r$.

| Condition | Term in the remainder |
| --- | --- |
| $j\notin I$ | Complement, including the terminal label |
| $j\in I$, $i< j-n$ | Old connected triple |
| $j\in I$, $i=j$, $k<j-n$ and the unique smallest edge touches $H$ | Old mixed mark paired with a clover at $j$ |
| $j\in I$, $j-n\le i<j$, $k<i-r$ and the unique smallest edge touches $H$ | Added covariance transported from $i$ to $j$ |

Here is the accounting. For Gaussian integration with covariance $C$ and background $z$, the quadratic part of the covariance of two forms $A,B$ is $4 z^\mathsf{T}ACBz$ and its constant part is $2\mathrm{tr}(ACBC)$. The first expression uses the symmetric part of $ACB$. The quadratic part of a connected triple is the sum over the three choices of a middle vertex of $8 z^\mathsf{T} A C B C D z$, for forms $A,B,D$. This follows by contracting the two linear terms with the centered quadratic term. The constant part has all three edges at the current label.

Apply these identities to the [seven entries](../../Lean/FiniteLevel/ParityGaussianCarry.lean). A mixed quadratic entry at the input to step $h$ has contracted one edge at a label strictly less than $h$. The connected quadratic triple has contracted two such edges. They can be at the same step by the direct triple formula, or at distinct steps by the pair formula applied to an inherited pair. A lift transports the open legs. Removal of the value at zero deletes the fully contracted term. Closing the remaining legs at $j$ therefore selects exactly the terms with largest label $j$. For the old triple both earlier edges must precede $j-n$. For an old mixed mark the two closing edges are at $j$. For the additional term the first edge joins $H$ to one mark before $i-r$, the second joins the other mark at $i$, and the open legs close at $j$. Both possible attachments of the second edge occur in the symmetrization of the earlier pair. The factor $4\cdot4/2=8$ on each agrees with the triangle. This gives the four rows with the **same sign**. In particular an old $XY$ edge by itself does not qualify for either mixed row.

**Check on the old $XY$ edge.** The [Gaussian response](../../Lean/FiniteLevel/ParityGaussianCarry.lean) contains the covariance of $H$ with $XY$. In [coupled at none](../../Lean/FiniteLevel/ParityMixedGaussian.lean) the term is $K.\mathrm{pair}(H,XY)$. In contrast, [gaussianOld](../../Lean/Observables/ParityTraceEntry.lean) uses the old connected triple and [inheritedFree](../../Lean/Observables/ParityEarlySigned.lean) with the two phase–clover indices. Likewise [oldPair](../../Lean/Observables/ParityFieldHalf.lean) pairs $X$ with the old $HY$ and $Y$ with the old $HX$. The added term enters [freeRemainder](../../Lean/Observables/ParityFieldBand.lean) with a plus sign. Thus if an $XY$ edge alone is old and the two phase edges close in the retained range, the real pair remains in the response. It is absent from both mixed subtractions. This checks the relevant definitions. The [paper argument](PARITY-PROOF.md#4-identification-of-the-four-wick-integrals) expands the conditional integrals.

## Four identities for the actual Gaussian integrals

[WickPartition.lean](../../Lean/Matching/WickPartition.lean) states the identities in `Grid.WickIdentities`. Define $S_j=\sum_{\nu<j}C_\nu$. Write

$$
 T(A,B,D)=\frac{gR^5}{4}\,8\mathrm{tr}(K B X A Y D),\qquad
 F_j=T(S_j,S_j,S_j).
$$

The three arguments correspond to $XY,HX,HY$ in that order. They need not commute, and $T$ need not be symmetric. Work with $u\ge b$, $w\ge b+n+r$.

1. For high $j$ outside the band, [physicalFree](../../Lean/Observables/ParityJointSum.lean) equals $F_{j+1}-F_j$.
2. For $j=m$, [terminalCoeff](../../Lean/Observables/ParitySchurSum.lean) equals $F_{m+1}-F_m$. This is the boundary of the finite recursion.
3. For $j$ in the band set $A=C_j$ and $U=S_{j-n}$. The [memoryValue](../../Lean/Observables/ParityTraceValue.lean) is

$$
 T(A,U,U)+T(U,A,U)+T(U,U,A)+T(A,U,A)+T(A,A,U).
$$

4. At the same $j$, [extraValue](../../Lean/Observables/ParityFieldTrace.lean) is the sum over $j-n\le i<j$ of the following four terms, with $B=C_i$ and $V=S_{i-r}$,

$$
 T(A,V,B)+T(B,V,A)+T(A,B,V)+T(B,A,V).
$$

**What Lean proves.** Given exactly these identities, `Grid.wick_remainder` rewrites the actual `freeRemainder` as the sum of these expressions. `Wick.partition` proves that their expansion is exactly the four rows above with multiplicity one, for any real vector space, trilinear map and family of inputs. `Wick.to_triangles` takes this sum and the two pointwise estimates on the unmasked $T(C_a,C_c,C_e)$ to the library criterion. In particular there is no $T(U,A,A)$ term in item 3. The contribution of an old $XY$ edge alone stays in the retained part. This proof is independent of the integer matrix tests.

### Derivation of the four identities on paper

Fix one choice of the actual linear lifts. At each step a deterministic coarse input gives a microscopic mean curl $z$ by composing the lifts. The earlier noises give independent centered translations of this curl. If $Z_S$ denotes their sum with covariance $S$, consider the coefficients containing each formal variable at most once in

$$
 \Phi_S(z)=\log\mathbb E\exp\big((z+Z_S)^\mathsf{T}M(z+Z_S)\big),
 \qquad M=hK+xX+yY.
$$

All computations may be made modulo $(h^2,x^2,y^2)$. Gaussian completion of the square, or Wick expansion to degree three, gives

$$
 \Phi_S(z)=
 \sum_{p=1}^3\frac{2^{p-1}}{p}\mathrm{tr}((SM)^p)
   +z^\mathsf{T}(M+2MSM+4MSMSM)z .
$$

For singular covariance, write $Z_S=B\xi$ in independent standard coordinates and complete the square in $\xi$. This gives the same expression by cyclicity. The coefficient of $hxy$ at zero is $8\mathrm{tr}(KSXSYS)$ by rotation and transpose. The factor converting it to the scaled observable is $(\beta R^3)^2/(d\beta^3)=gR^5/4$. Here $d=Ra_{\mathrm{mesh}}$ and $\beta=4/(a_{\mathrm{mesh}}g)$. Each of the three quadratic forms contributes one $\beta^{-1}$ in the normalized curl coordinates. This agrees with [state_mesh](../../Lean/Observables/ParityStateScale.lean).

**Induction over the seven coefficients.** For zero prior covariance, the only nonzero entries are the three bare forms. Adding noise of covariance $C_j$ acts by $\log\mathbb E_{C_j}\exp\Phi_{S_j}$, which is $\Phi_{S_{j+1}}$ at the lifted input. Extracting the three first-order coefficients gives means. A second-order coefficient is its previous mean plus the corresponding pair covariance. The third-order coefficient is its previous mean plus the three covariances with the inherited pairs plus the third cumulant. These are exactly the operations in [ResponseState.advance](../../Lean/FiniteLevel/ParityGaussianCarry.lean). That update subtracts the value at zero of $XY$ and $HXY$. Any removed input constant factors out of the exponential and changes only its own coefficient in the logarithm. Thus centering $XY$ never alters $HXY$. Since $HXY$ was centered after the previous step, the new value at zero is the difference of consecutive values. This gives items 1 and 2, with the final Gaussian [boundary](../../Lean/Observables/ParitySchurList.lean) closing the last legs at zero.

**The two memory terms.** Under [back](../../Lean/Observables/ParityEarlyLift.lean) the deterministic input of an earlier state is the same composed lift, with no intervening noise added. Evaluating the centered $hxy$ quadratic from $4MS_{j-n}MS_{j-n}M$ on the $j$ noise and taking its mean inserts $A$ at one of the three edges. This gives the first three terms of item 3. The two [inherited mixed covariances](../../Lean/Observables/ParityEarlySigned.lean) use the $hx,hy$ quadratics from $2MUM$. Pairing each with the remaining centered clover at $j$ gives the last two terms of item 3. A constant shift in either argument of this covariance drops out.

**The transported correction.** The [earlier mixed mark](../../Lean/Observables/ParityFieldPast.lean) has its one contracted phase edge in $V$. The [pair difference](../../Lean/Observables/ParityFieldHalf.lean) at $i$ removes the constant from the covariance with the remaining clover. Its open quadratic is $4z^\mathsf{T}X B D z$ for earlier symmetric mark matrix $D$ and remaining clover $X$, and likewise for $Y$. For the $hy$ mark, $D=2(KVY+YVK)$. Closing at $j$ thus yields $T(A,B,V)+T(B,A,V)$ after scaling. The $hx$ mark yields the other two terms. The [recursion through earlier steps](../../Lean/Observables/ParityFieldRoll.lean) adds one such correction at each $i$ and transports the others by deterministic lifts, which gives item 4.

[CommonCurl](../../Lean/Matching/CommonCurl.lean) checks the common microscopic curl maps, high noise and terminal section. The [checked matrix identities](../../Lean/Matching/WickMatrices.lean) convert the corresponding raw traces to the four triangle expressions. The [four integral identities](PARITY-PROOF.md#correspondence-with-the-checked-matrix-statements) follow from [integrated_of_forms](../../Lean/Matching/IntegratedHistory.lean) with the [microscopic matrices](../../Lean/Matching/BareHistory.lean).

## Two estimates that suffice

Use periodic lattice distance, equivalent up to fixed factors to the shortest coordinate path length. Write $|C_j(x,z)|$ for the maximum over face and color labels. It suffices to prove

$$
 \begin{aligned}
 |C_j(x,z)|&\le A s_j^{-3}\exp(-c\,\mathrm{dist}(x,z)/s_j),\quad j<m,\\
 |C_m(x,z)|&\le A_v s_m^{-3},\\
 |K(z)|&\le A(1+|z|)^{-2},\qquad
 |\nabla K(z)|\le A(1+|z|)^{-3}.
 \end{aligned} \tag{1}
$$

Here $K$ is translation invariant on the periodic curl coordinates, $\nabla$ is any single lattice difference and $|z|$ denotes distance from zero. Since $N/s_m=16v$, the terminal estimate also gives the exponential form with a larger $v$-dependent constant.

### The summation from (1)

The ordinary edge is bounded by $C s_a^{-3}\exp(-c'R/s_a)$, allowing for the bounded clover offsets. For the two edges incident to $H$, let $s=\min(s_c,s_e)$ and $t=\max(s_c,s_e)$. By transpose symmetry put the smaller scale at $x$. Choose $0<\theta<1$. We claim

$$
 |(C_c K C_e)(x,y)|\le C_\theta s^\theta(t+R)^{-2-\theta}. \tag{2}
$$

Indeed subtract $K(x-w')$ from $K(z-w')$ under the sum over $z,w'$ using the zero sum on the smaller leg. For any displacement $h$, (1) implies

$$
 |K(q+h)-K(q)|\le C_\theta |h|^\theta
 \left[(1+|q|)^{-2-\theta}+(1+|q+h|)^{-2-\theta}\right].
$$

For $|h|$ at most half the smaller endpoint distance, telescope along a shortest path and use the difference bound. Otherwise the smaller endpoint controls the size estimate and $|h|$ dominates that distance. The zero displacement is immediate.

For $0<p<3$, convolution of $(1+|q|)^{-p}$ with $t^{-3}\exp(-c|q|/t)$ is bounded by $C(t+|q|)^{-p}$. For $|q|\le 2t$, sum the power inside radius $4t$ and use its supremum beyond. Otherwise split at power-kernel radius $|q|/2$. Inside that radius the exponential supplies $\exp(-c|q|/(2t))$ and the power sums to $O(|q|^{3-p})$. Outside use the mass of the exponential. Shell counts are bounded by the infinite-lattice counts using shortest representatives. Apply this with $p=2+\theta$. The smaller leg has moment $O(s^\theta)$, and absorbing $|z-x|^\theta$ into a slower exponential leaves the same estimate after the second convolution. Explicitly, if $R>2t$, the portion $|z-x|>R/2$ costs at most $C s^\theta t^{-p}\exp(-c'R/s)$, bounded by $C s^\theta R^{-p}$. The other portion uses $\mathrm{dist}(z,y)\ge R/2$. This proves (2).

For $h=\max(c,e)$ put $y_i=R/s_i=2\ell^{w-i}$. Consequently, apart from a fixed constant and $g$,

$$
 |W(a,c,e)|\ \lesssim\
   y_a^3 e^{-c' y_a}\,
   \ell^{-\theta|c-e|}\,
   \frac{y_h^2}{(1+y_h)^{2+\theta}} . \tag{3}
$$

Write $F_a=y_a^3e^{-c'y_a}$ and $G_h=y_h^2/(1+y_h)^{2+\theta}$. Both are summable uniformly in $w$ by extending their indices relative to $w$ to all of $\mathbb Z$. At fixed $h$ there are at most two orders for each difference $|c-e|$. Terms with a terminal label have $a=m$ or $h=m$, so their absolute sum is at most $C_v g(\ell^{-3u}+\ell^{-2u})$.

For the other terms the four rows give independent decay in $b,n,r$.

* In row 1, $\max(a,h)$ is outside the window, so at least one of $a,h$ is outside. The coarse tails decay at least as $\ell^{-2b}$, the fine ones at least as $\ell^{-\theta b}$.
* In row 2, if the largest edge touches $H$, then $|c-e|>n$. If it is $XY$, we have $h<a-n$. After summing the phase difference, sum $G_h\le y_h^{-\theta}$ over $h<a-n$. This geometric sum is at most $C y_a^{-\theta}\ell^{-\theta n}$, and $\sum_a F_a y_a^{-\theta}$ is bounded uniformly in $w$.
* In rows 3 and 4 the smallest edge touches $H$. The other phase edge is at least the middle label. The difference exceeds $n$ in row 3 and $r$ in row 4, so sum the corresponding geometric tail.

Combining (1) with the partition gives

$$
 |R_G|\le C_\theta g\big(\ell^{-\theta b}+\ell^{-\theta n}+\ell^{-\theta r}\big)
       + C_{v,\theta}g\ell^{-2u}.
$$

No relation such as $n,r\ge 2b$ is needed. The geometric constraints $u\ge b$ and $w\ge b+n+r$ still place the requested windows inside the history. Constants for the separate scalar tests may depend on $b,n$, so the ordered choices there still matter.

### The conditional sum in Lean

The library theorem [YMCS.CloverTail.scale_sum](../../Lean/Observables/ParityScalarSum.lean) takes a finite set of labels and a function $W$ with all retained terms set to zero. It requires the four-row support condition above. Its definition of the middle label is $\max(\min(c,e),\min(a,\max(c,e)))$, which also covers ties.

Set $q=\ell^{-\theta}$ and $d_i=|i-w|$. The pointwise assumptions on this $W$ follow from (3). The [full formal proof](../../Lean/Matching/WilsonSpatial.lean) takes $\theta=1/2$ and allows a constant depending on the fixed stopping grid throughout.

* Off the terminal scale, $F_a\le C q^{2d_a}$ and $G_h\le C q^{d_h}$. The first uses $2\theta<3$ on the coarse side and exponential decay in $y_a$ on the fine side. Thus one can take $|W|\le A q^{2d_a+d_h+|c-e|}$.
* On the terminal scale, use $|W|\le B q^{d_h+|c-e|}$ when $a=m$, and $|W|\le B q^{d_a+|c-e|}$ otherwise. Here $B=C_v g\ell^{-2u}$ absorbs the terminal factor, using $F_m=O(\ell^{-3u})$ or $G_m=O(\ell^{-2u})$. If both equal $m$, the first bound applies.

Lean gives the absolute sum bound $4(4/(1-q))^3 [A(q^b+q^n+q^r)+B]$. To see why no polynomial prefactor is needed, put $t=\min(b,n,r)$. On the four rows either $t\le d_a+d_h$ or $t\le |c-e|$. In the first case extract $q^t$ and sum $q^{d_a} q^{|d_h-(t-d_a)_+|} q^{|c-e|}$. In the second case shift the phase difference by $t$ instead. Each shifted distance has uniformly bounded multiplicity. The proof works for every finite label set and leaves the constants independent of the total number of steps.

[triangleTest.small](../../Lean/Observables/ParityScalarTriangle.lean) uses a terminal factor $B_0 q^u$ with $B_0$ fixed before the windows. The bound above fits because $\ell^{-2u}\le q^u$. At fixed $L,v$ one may include the dependence on the stopping grid in $B_0$. Applying this result to [fixed_cube_target](../../Lean/Observables/ParityScalarTarget.lean) gives leading-order matching and the strict interacting sign without another signed estimate.

## The covariance bounds in Lean

[Grid.full_spatial_histories](../../Lean/Observables/ParityTailChoice.lean) chooses a sufficiently large odd block size $\ell\ge32$ for both the signed comparison and the curl estimates. The lower cutoff on $\ell$ can depend on $\tau>0$. The theorem does not assert that every odd $\ell\ge32$ works. [Grid.CurlBounds](../../Lean/Observables/ParityTailGrid.lean) states the first two lines of (1) simultaneously for all aligned histories of that scheme, all choices of the Gaussian cores and all pairs of faces. The constants are chosen before $L,v,u,w$ and before the comparison tolerance and window sizes. [fixed_cube_transport](../../Lean/Observables/ParityScalarCube.lean) gives the same statement together with the comparison on one fixed cube.

### High covariances from a local plaquette

Work at the trivial configuration throughout. The maps are the **linear** Schur lifts at that configuration. A path specifies the sequence of frames, branches and conditional Gaussian integrations. No estimate on derivatives at arbitrary fluctuating backgrounds is used.

Write $P_j$ for the composition from the input of integration $j$ to the microscopic grid, $o_j$ for the corresponding coarse address, and $D_x$ for a single oriented color component of the periodic plaquette curl. For a link coordinate $a$ with site $z_a$, the bound is

$$
 \sum_a |(D_x P_j)_a|\, e^{\sigma\,\mathrm{dist}(o_j(x),z_a)}
 \le C\ell^{-2j}.
$$

This is the **composite** estimate in [Pure.curl_prices](../../Lean/FiniteLevel/PureCompose.lean). It has one constant for all $j$. The [induction](../../Lean/FiniteLevel/PureChain.lean) controls a curl and a first difference together. The latter gains $2^{-j}$ beyond $\ell^{-2j}$, allowing the former to absorb the error at every step. The level-zero setup in the price supplies an exponential weight. Its quantifier over products of admissible tangent maps is what lets the result apply at level one.

[low_rows](../../Lean/Observables/ParityTailLinear.lean) identifies the actual lift with that tangent map in link coordinates. [Reaches.advance](../../Lean/Observables/ParityTailRoute.lean) checks the admissible stage at each passage and [reaches_high and reaches_last](../../Lean/Observables/ParityTailHistory.lean) verify the whole product, including changes of frame. The addresses satisfy

$$
 \frac{\mathrm{dist}(x,y)+12}{s_j}
 \le \mathrm{dist}(o_j(x),o_j(y))+12.
$$

Thus one can [apply the weighted row directly](../../Lean/Observables/ParityTailDecay.lean) to an arbitrary input field. This avoids differentiating a nonlinear plaquette energy and requires no small-field restriction. For comparison, the earlier analytic [Rated](../../Lean/Observables/ViewCost.lean) condition controls a series for $f-z$ for some constant $z$.

For a free link and color $\xi$ with site $z_\xi$, write $B_{j,\xi}$ for its column of the high noise map in link coordinates. [high_fades](../../Lean/Observables/ParityTailPulse.lean) uses the actual Gaussian square root tested on the [coordinate basis](../../Lean/Regulator/LinearWhitening.lean). Fixed links vanish. For $0<\mu\le\min(\sigma,\gamma/\ell)$ this gives

$$
 |D_xP_j B_{j,\xi}|\le
  C s_j^{-2} D\varepsilon_j
  \exp(-\mu\,\mathrm{dist}(o_j(x),z_\xi)).
$$

Here $\varepsilon_j^2=1/F_j$ and $F_j$ is the output coupling parameter. The [exact identity](../../Lean/Observables/ParityTailScale.lean) $\beta\varepsilon_j^2=\ell s_j$ restores one power of scale in the covariance. Multiply two columns and sum. Spend half the exponential on the distance between their endpoints and the other half on the distance to the first endpoint. The [remaining sum over sites and colors](../../Lean/Observables/ParityTailGram.lean) is uniformly bounded. Address rounding costs at most $e^{6\mu}$. This gives [Linked.high_covariance](../../Lean/Observables/ParityTailCovariance.lean) with rate $\mu/2$ and power $s_j^{-3}$.

### Terminal covariance at fixed stopping grid

The terminal noise lives on the range of the Schur feature map. The [section used to generate the field](../../Lean/FiniteLevel/SchurTerminal.lean) can add an uncontrolled null component. There are two ingredients to dispensing with it.

1. For any positive Schur symbol $C$, zero quadratic energy at positive coupling is equivalent to zero curvature energy $E(A)=\sum_{\mathrm{colors}}\|\mathrm{curl}\,A\|^2$ (each unoriented plaquette counted once). The [proof](../../Lean/Observables/ParityTailNull.lean) uses the horizontal-current duality. Zero energy forces the current to vanish. Pairing against the current of *any* other positive symbol then gives zero, in particular for the Wilson symbol. This includes the harmonic modes. The minimized energy is the sum of a nonnegative fine energy and a nonnegative penalty, so a null field lifts to a null field. [Linked.terminal_curl](../../Lean/Observables/ParityTailFlat.lean) proves invariance of each original curl through all $m$ lifts.
2. For the actual [sequence of Schur symbols](../../Lean/Observables/ParityTailOrbit.lean), the [uniform Wilson comparison](../../Lean/Regulator/WilsonComparison.lean) already gives
   $c_\tau\beta_m E(A)\le Q_m(A)$.
   A terminal unit column has $Q_m(A)=1$ by isometry. To choose a bounded representative, apply the unit-coupling Wilson feature map on the stopping grid and then its fixed linear right inverse $J$. The feature has squared norm $E(A)$. The [representative estimate](../../Lean/Observables/ParityTailSection.lean) is therefore $\beta_m\|A_{\mathrm{rep}}\|_\infty^2\le\|J\|^2/c_\tau$. The difference from the given field has zero curvature. This construction avoids estimating the original right inverse.

Apply the composite row estimate with decay rate zero and use $\beta/\beta_m=s_m$. The number of terminal columns is at most the real dimension of the ambient feature space. Consequently [Linked.terminal_covariance](../../Lean/Observables/ParityTailTerminal.lean) bounds the terminal Gram matrix by $C^2 s_m^{-3}\dim_{\mathbb R}(\mathrm{Ambient})\,\|J\|^2/c_\tau$. Both the dimension and $J$ are evaluated on the [cube of side $16v$](../../Lean/Observables/ParityTailGrid.lean), independently of $u,w$.

## An alternative kernel estimate

The [main proof](PARITY-PROOF.md#2-a-uniform-kernel-for-the-actual-wilson-quadratic-form) uses finite-range polynomials. Here is another argument using smooth frequency cutoffs. Use one orientation $i<j$ for each plane throughout this section. With both orientations the inverse curl acquires an extra factor of $1/2$.

Let $D(k)$ be the Fourier matrix of the lattice curl and $\lambda(k)=\sum_\nu |e^{ik_\nu}-1|^2$. For $k\ne0$, $U(k)=D(k)^*/\lambda(k)$ is a right inverse on the curl image, returning the transverse potential. Use the zero matrix at $k=0$. Write $H_N(k)$ for the link matrix of the quadratic phase, with the factor of one half relative to its Hessian. The [Ward and harmonic identities](../../Lean/FiniteLevel/ParityWilsonCurl.lean) permit the representative
$K_N(k)=U(k)^*H_N(k)U(k)$.
Its zero value at the origin is immaterial.

The required input concerns **all** entries of $H_N$, before restriction to the axial line. The [two-vertex formula](MATCHING.md#the-common-fourier-line) gives a periodic smooth extension in transfer momentum by retaining the finite antiperiodic sum and the link phases. In the unshifted link convention each vertex is a sum of forward and backward exponentials, so no discontinuous half-angle choice is needed. Real symmetrization can be performed by combining the values at $k$ and $-k$. The propagator denominator $(2-\sum_i\cos p_i)^2+\sum_i\sin^2 p_i$ equals $1+2\sum_{i<j}(1-\cos p_i)(1-\cos p_j)\ge 1$. Thus every fixed number of derivatives is uniformly bounded, independent of $N$. The term with the second link derivative is local and has the same bound. The [harmonic identity](../../Lean/FiniteLevel/ParityWilsonHarmonic.lean) gives $H_N(0)=0$. It follows on $|k|\asymp h$ that derivatives of order $d$ of $K_N$ are $O_d(h^{-1-d})$, using $U=O(h^{-1})$. For a first lattice difference the extra multiplier $e^{ik_\nu}-1$ improves this to $O_d(h^{-d})$.

For completeness, partition nonzero momenta by a smooth dyadic partition near zero and one smooth periodic exterior part. Annuli have $h\gtrsim 1/N$ and contain $O((Nh)^3)$ grid points. For derivative order in position $q=0,1$, the absolute inverse sum on one annulus is at most $C h^{2+q}$. Four periodic differences in a momentum coordinate with maximal folded position give the improved bound $C h^{2+q}(1+h|z|)^{-4}$. Each difference costs $C/(Nh)$ by integrating the derivative of the smooth annular multiplier; the shifted supports together still contain $O((Nh)^3)$ points. Division by $|e^{2\pi i z_\nu/N}-1|^4$ contributes at most $C(N/|z|)^4$ away from zero. Summing the two geometric ranges separated by $h|z|=1$ gives precisely the two kernel bounds of (1). This argument uses a smooth annular cutoff before differencing, including for the innermost annulus.

## Formal verification

1. [Actual integrals](../../Lean/Matching/BareHistory.lean) applies the Gaussian induction to the physical seven entries on a common path. The [finite regressions](../../Tests/Finite/check_gaussian_tail.py) exercise 291 integer matrix cases, 4,459 single assignments of labels and 138 examples with exact quadrature across changing spaces. The regressions are separate from the proof.
2. [Wilson regularity](../../Lean/Matching/WilsonRegularity.lean) gives the kernel estimate for all entries via the finite-range polynomials.
3. [The periodic convolution](../../Lean/Matching/PeriodicContraction.lean), [labeled triangle estimate](../../Lean/Matching/TrianglePrice.lean) and [path estimate](../../Lean/Matching/WilsonSpatial.lean) establish `pointwise` with the same matrices. [ContinuumParity](../../Lean/Matching/ContinuumParity.lean) applies the geometric summation to prove matching. The [centered coefficient](../../Lean/Matching/CenteredValue.lean) gives the separate numerical limit.
