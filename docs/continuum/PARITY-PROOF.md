# A parity-odd two-point function on small fixed cubes

**31 December 2026.** We compute the leading parity-odd term of a separated continuum correlation in the normalized SU(2) gauge integral. The proof first matches the full integral to an explicit centered Gaussian calculation. The strict signs already follow at this stage. We then [evaluate the coefficient](ODD-COEFFICIENT.md). The [Lean theorem](../../Lean/Matching/PhysicalParity.lean) states the limit directly for the continuum correlation. The [verification table](#verification-boundary) maps the argument to source.

## Statement and scope

Fix $g=g_3^2>0$. Use the same cube of side $L$ for measurement and subtraction. In the [time convention](../../Lean/Observables/ParityClover.lean) of this paper, direction 2 is time. Define the ordered continuum correlation
$$
 C_k(d)=\langle Q_{00}(\tfrac d2 e_2)\,Q_{01}(-\tfrac d2 e_2)\rangle_k,
 \qquad P_k(d)=\mathrm{Im}C_k(d).
$$
The sites have equal spatial coordinates. Write the second time modulo $L$. The shear mean vanishes, so the pair is connected. Spatial reflection gives $C_k(d)=\mathrm i P_k(d)$ and level reversal gives $P_{-k}(d)=-P_k(d)$.

**Theorem.** There is an odd block size $\ell\ge32$ such that, for every sufficiently small fixed $L>0$ and then every sufficiently large fixed integer $v$, along $d_u=L/(8v\ell^u)$,

$$
 \lim_{u\to\infty}d_u^5 C_k(d_u)=-\frac{3\mathrm i k g}{32\pi^3},
 \qquad k\in\{-1,0,1\}.
$$

The mesh limit defining $C_k(d_u)$ is taken at each fixed $u$ before sending $u$ to infinity. In particular the level-one imaginary part is strictly negative at all sufficiently large $u$. The level-zero pair vanishes at every coupling, so even one of these fixed physical separations distinguishes the theories in this family of observables. The sign also implies strictly positive diagonal and shear autocorrelations by [reflection positivity](../../Lean/Observables/ParityClover.lean).

The theorem concerns the continuum limit of the **full normalized gauge integral**. Its leading coefficient agrees with the [tree-level prediction from three linearized Maxwell–Chern–Simons fields](../INTRODUCTION.md#a-parity-odd-continuum-observable). The coefficient does not test the cubic interaction independently. The proof applies at short distances along the stated sequences in a fixed volume. General sequences approaching coincidence, arbitrary levels, removal of the spatial periods and a mass gap remain open.

### Regulator and normalization

On a cubic mesh of spacing $a$ take periodic SU(2) links with product Haar probability $dU$. Write $\beta=4/(ag)$ and $W(U)=\sum_p(1-\tfrac12\mathrm{Re}\mathrm{tr} U_p)$. The [Wilson operator](../../Lean/Regulator/TorusRegulator.lean#L100) has mass $-1$ in lattice units and Wilson parameter one. Its covariant shifts $S_j$ carry a minus sign at each fermion seam. With Pauli matrices $\sigma_i$,
$$
 D_W=2I-\sum_{j=0}^2
 \left(\frac{1-\gamma_j}{2}S_j+\frac{1+\gamma_j}{2}S_j^\dagger\right),
 \quad(\gamma_0,\gamma_1,\gamma_2)=(\sigma_2,-\sigma_1,\sigma_3).
$$
The weights are $e^{-\beta W}d_k(U)$ with $d_1=\det D_W$, $d_{-1}=\overline{d_1}$ and $d_0=1$. Divide every expectation by the integral of the same weight. The [clover](../../Lean/Regulator/TorusObservables.lean#L46) uses the four equally oriented plaquettes through $x$ normal to direction $i$, based at $x$. Set
$$
 B_i^{\mathrm{clover}}(x)=\frac{1}{8\mathrm i}\sum_{P}(P-P^{-1}),\qquad
 Y_{ij}(x)=\frac{\beta}{2}\mathrm{tr}(B_i^{\mathrm{clover}}(x) B_j^{\mathrm{clover}}(x)).
$$
At fixed separated points take the continuum limit of products of $a^{-3}(Y_{ij}(x)-\langle Y_{ij}(0)\rangle_{L^3,a})$. Existence and uniqueness come from [the fixed-torus construction](../../Lean/Observables/FixedTorusFields.lean). Both reference terms drop out of the mixed pair because the shear mean vanishes. In particular the [level-one check](../../Lean/Matching/BareRatioCheck.lean) can be stated directly with the imaginary determinant, both unsubtracted lattice quadratics and the full partition function.

## 1. Input from the signed integral

Fix any admissible positive scheme parameter $\tau$. Use [Grid.fixed_cube_target](../../Lean/Observables/ParityScalarTarget.lean) with $\tau,g$ to choose $\ell$, the scheme and rule, then $L,v$ as stated and the controls. These choices precede the tolerance. Put

$$
 m=w+u,\qquad R=2\ell^w,\qquad N=16v\ell^m,\qquad
 a_{\mathrm{mesh}}=L/N,\qquad \beta=4/(g a_{\mathrm{mesh}}),\qquad \alpha=\beta R^3.
$$

The [path grid and sites](../../Lean/Observables/ParitySchurSite.lean), [mesh relation](../../Lean/Observables/ParityCubeComparison.lean) and [seam separation](../../Lean/Observables/ParityWilsonSeam.lean) give $d_u=R a_{\mathrm{mesh}}$ and the first lattice site minus the second equal to $R e_2$ modulo $N$. Distances below are in lattice units. Use the shortest periodic $\ell^1$ distance, exactly [the path metric](../../Lean/Regulator/PeriodDistance.lean).

The [proved comparison](../../Lean/Observables/ParityScalarCompare.lean) says that for each $\varepsilon>0$, for successively sufficiently large $b,n,r,u,w$, the set of allowed remainders is nonempty and every member satisfies

$$
 |d_u^5P_1(d_u)-G_{\mathrm{cen}}(u,w)+R_G|<\varepsilon . \tag{1}
$$

Here $b$ is the half-width of the retained band and $n,r$ are the two lengths of history kept in successive comparisons. $G_{\mathrm{cen}}$ is the centered Gaussian model with the actual Wilson slope. All nonlinear errors and normalization errors are already in (1). In particular, this starting point needs no interchange of a weak-field expansion with a growing-dimensional integral. It suffices to bound $R_G$ for the **same** allowed paths. We may impose $u\ge b$ and $w\ge b+n+r$.

We will prove, for any fixed $0<\theta<1$,

$$
 |R_G|\le Cg\big(\ell^{-\theta b}+\ell^{-\theta n}+\ell^{-\theta r}\big)
               + C_v g\ell^{-2u}. \tag{2}
$$

Constants may depend on the fixed scheme and $\theta$. The constant in the second term may also depend on the fixed terminal side $16v$. Neither constant depends on the windows, the two refinement indices or the choice of common history.

## 2. A uniform kernel for the actual Wilson quadratic form

### Link coordinates

Write the Wilson quadratic phase $H(A)=\tfrac12 D^2\mathrm{odd}(0)[A,A]$ as $A^{\mathsf T} H_N A$ in real link and color coordinates. Its symmetric matrix is translation invariant by [slide](../../Lean/FiniteLevel/ParityWilsonHarmonic.lean), hence a periodic convolution. Its row sums vanish separately for each input color and direction by `harmonic` in the same file. The [bubble identity](../../Lean/FiniteLevel/ParityWilsonBubble.lean) gives, for unit link coordinates $a,b$,

$$
 H_N(a,b)=-\tfrac12\mathrm{Im}\mathrm{Tr}(G V_a G V_b),\qquad G=D(1)^{-1}.
$$

The second-derivative contact term vanishes. Each [vertex](../../Lean/FiniteLevel/ParityDiracVertex.lean) has bounded entries and support on the two endpoints of its link, including at an antiperiodic seam.

Here is a direct uniform locality proof for **all** entries. In the [antiperiodic basis](../../Lean/FiniteLevel/ParityBlochInverse.lean) the free inverse is a spin polynomial of range one divided by

$$
 M(p)=1+2\sum_{i<j}(1-\cos p_i)(1-\cos p_j)\in[1,25].
$$

Indeed the numerator is [the conjugate spin symbol](../../Lean/FiniteLevel/SlopeResolvent.lean), uniformly bounded. Use
$M^{-1}=25^{-1}\sum_{s\ge0}(1-M/25)^s$.
The $s$th term including the numerator has matrix norm at most $C(24/25)^s$ and lattice range at most $2s+1$. For the range assertion, each exponential in the two trigonometric polynomials translates by one of their integer exponents. Antiperiodic wrapping multiplies a translation by a sign and cannot shorten the necessary number of steps below the periodic distance. The norm bound on an entry follows by the normalized Fourier average, including the fixed spin and color dimensions. Summing from $2s+1\ge |x-y|$ yields $|G(x,y)|\le C e^{-c|x-y|}$. The trace in the bubble only sums over endpoint and internal indices of the two fixed links. Consequently

$$
 |H_N(z)|\le C e^{-c|z|},\qquad \sum_z H_N(z)=0. \tag{3}
$$

All matrix bounds below are entrywise. Internal dimensions are fixed. For the formal proof, [DiracEntryDecay](../../Lean/Matching/DiracEntryDecay.lean) specializes the library free propagator to the actual inverse by uniqueness. Each differentiated link has at most eight possible endpoint states including spin and color. In the [trace estimate](../../Lean/Matching/BubbleTrace.lean) each inverse leg joins states whose separation is at least the separation of the links minus two. Summing the exponentially decaying bound against $(1+|z|)^4$ gives a uniform fourth absolute moment.

### Curl coordinates and orientation

Use one orientation $i<j$ per plane, based at the lower corner. This means restricting each Gram matrix from all [ordered faces](../../Lean/Regulator/IntervalRows.lean) to these rows and columns. The reversed face is its negative at that same site, and the diagonal face is zero, by [the definition of face](../../Lean/FiniteLevel/CurlPetal.lean). Use these signs also in the clover matrices. In particular the [path curl](../../Lean/Regulator/ReferenceCurl.lean) at $(((x,i),c),j)$ and the [four-link formula](../../Lean/Regulator/SignedLeg.lean) give $A_i^c(x)+A_j^c(x+e_i)-A_i^c(x+e_j)-A_j^c(x)$. This is the same oriented face used by the clovers. The restriction preserves the entrywise bounds and zero sums.

Under the Fourier convention $A(x)=\sum_k e^{ik\cdot x}\widehat A(k)$ put $\delta_i=e^{ik_i}-1$, $\lambda=\sum_i|\delta_i|^2$, $D A=(\delta_i A_j-\delta_j A_i)_{i<j}$. Then

$$
 D^*D=\lambda I-\delta\delta^*,\qquad U=D^*/\lambda\quad(k\ne0),\qquad U(0)=0 .
$$

The first equality follows by summing $\bar\delta_i(\delta_i A_j-\delta_j A_i)$ over $i$ at each $j$. With **all ordered** faces and their ordinary Euclidean inner product one instead has twice this $D^*D$, so the corresponding $U$ would be $D^*/(2\lambda)$. In the single-orientation convention $DUD=D$ also at the origin. Thus $A-UD A$ is flat. The [flat-direction identity](../../Lean/FiniteLevel/ParityWilsonCurl.lean) includes all harmonic fields, so $K=U^* H_N U$ represents the full phase on curls. The zero mode and the choice off the curl image introduce no extra terms. This kernel is real in position space and symmetric under simultaneous transpose and displacement reversal.

### A finite-range expansion

Each entry of $K$ is a sum of a fixed number of convolutions of entries of $H_N$ with scalar kernels $J$ whose Fourier multipliers are products of two oriented difference factors divided by $\lambda^2$. The factors are $\delta_i$ or $\bar\delta_i$ up to sign. Take the multiplier zero at the origin. We prove, for $q=0,1,2$ and arbitrary coordinate differences,

$$
 |\nabla^q J(z)|\le C(1+|z|)^{-1-q}. \tag{4}
$$

Set $x=\lambda/12\in[0,1]$. Define polynomials $a_0=1$, $b_0=0$ and
$$
 a_{j+1}=a_j(1-4^j x a_j),\qquad
 b_{j+1}=b_j+4^j a_j^2,\qquad
 B_j=b_j(1+a_j)(1+a_j^2),\qquad p_j=B_{j+1}^2-B_j^2 .
$$

For $s=2^j$ we have $\deg p_j\le16s$ and, writing $w_j=x^2p_j(x)$,

$$
 0\le w_j\le1,\qquad (s^2 x)^4 w_j\le2,\qquad
 \sum_{j\ge0} w_j=1\quad (x>0).
$$

These assertions are [checked in Lean](../../Lean/Matching/LaplacianShell.lean). In brief, $y_j=4^j x a_j$ obeys $y_{j+1}=4y_j(1-y_j)$ and stays in $[0,1]$. Hence $a_j$ decreases from one, and tends to zero for $x>0$. The identity $xb_j=1-a_j$ gives $xB_j=1-a_j^4$. Telescope its square and use $w_j\le2a_j^4$.

Replace $\lambda^{-2}$ in each term by $p_j(\lambda/12)/144$ and sum in $j$. At zero the numerator kills each polynomial term separately. Elsewhere this is the exact expansion. Since $\lambda/12$ has lattice range one, the $j$th piece after $q$ additional differences has support in $|z|\le16s+2+q\le20s$. Its multiplier at nonzero $k$ has modulus at most
$$
 C \rho^{q-2}\min(1,(s\rho)^{-8}),\qquad
 \rho=\max_i|k_i|,\quad k_i\in[-\pi,\pi).
$$
Here $\lambda\asymp\rho^2$ by the elementary sine bounds.

On a dyadic shell $h\le\rho<2h$ there are at most $C(Nh)^3$ nonzero modes whenever the shell is nonempty, since then $2h>2\pi/N$. After division by $N^3$ the absolute inverse sum on this shell is bounded by $C h^{q+1}\min(1,(sh)^{-8})$. Summing over dyadic $h$ below and above $1/s$ gives $Cs^{-q-1}$, also for $s>N$. This bound is summable in $j$ and only $20s\ge |z|$ can contribute. This proves (4) uniformly even for the smallest nonzero mode.

One can also sum by the exact folded integer $\ell^1$ radius $a$. The [formal estimate](../../Lean/Matching/BandVolume.lean) uses at most $8(a+1)^2$ modes per shell. For $a\ge1$, $\lambda\asymp(a/N)^2$. Put $u_0=s/N$. The shell bound is
$$
 C N^{-q-1} a^q \min(1,(u_0a)^{-8})
 \le C' s^{-q-1}\frac{u_0}{(1+u_0a)^2}.
$$
This follows by bounding $z^q(1+z)^2\min(1,z^{-8})$ separately on either side of one. The fraction is at most $(1+u_0(a-1))^{-1}-(1+u_0a)^{-1}$, so the sum is uniform down to the first nonzero radius.

Finally subtract $\nabla^q J(z)$ inside $H_N*\nabla^q J$ by (3). For a displacement $y$ with $|y|\le |z|/2$, telescope along a shortest lattice path. Equation (4) bounds the difference by $C |y|(1+|z|)^{-2-q}$ for $q=0,1$. For $|y|>|z|/2$ use boundedness in (4) and the exponential tail in (3). The number of sites on each radius-$r$ shell is at most $C(1+r)^2$ by folded integer representatives. Thus

$$
 |K(z)|\le C(1+|z|)^{-2},\qquad |\nabla K(z)|\le C(1+|z|)^{-3}. \tag{5}
$$

The [formal cancellation](../../Lean/Matching/HessianConvolution.lean) uses a single weighted bound for both ranges. Along the path from $z$ to $z-y$, each point $z'$ satisfies $1+|z|\le(1+|z'|)(1+|y|)$. After multiplying by $(1+|z|)^{2+q}$ the telescoped difference is at most $C|y|(1+|y|)^{2+q}$. The fourth moment suffices for $q=0,1$. This argument controls the full link Hessian before the inverse curl, including off-axis entries.

## 3. The common Gaussian space for a path

Take a member of `omittedValues` in (1), with its path and readings fixed. The [Schur path](../../Lean/Observables/ParitySchurPath.lean) uses the cores `pairCores` from these readings. There are $m$ high stages and a terminal Gaussian. We now identify every Gaussian below with variables from this particular path.

* For $0\le j<m$, let $P_j$ send a tangent input of stage $j$ back to the original links by `back 0 j`. Let $L_j$ be the minimizing lift, including the equality of frames at the adjoining steps. Let $B_j$ be the high map and $Z_j$ a standard Gaussian in the free-coordinate space. Use independent $Z_j$ across steps. The [actual stage law](../../Lean/Observables/ParitySchurEdge.lean) is the law of $L_j A+B_j Z_j$.
* At the last output, $P_m$ is [fromLast](../../Lean/Observables/ParityTailHistory.lean) with the final frame identification, so also $P_m=P_{m-1}L_{m-1}$. $B_m$ is the [terminal section](../../Lean/FiniteLevel/SchurTerminal.lean) on the range of the feature map and $Z_m$ is an independent standard Gaussian there. The [terminal route](../../Lean/Observables/ParitySchurList.lean) uses exactly this pushforward.
* The [common curl lemmas](../../Lean/Matching/CommonCurl.lean) prove composition of the lifts, equality of the high maps and the microscopic field identity. In particular, writing $p_j=\sqrt\beta D P_j$ and $\xi_j=p_j B_j Z_j$,
$$
 p_j(L_j A+B_j Z_j)=p_{j+1}A+\xi_j .
$$
At the final high step this is the definition of `fromLast` and linearity. Deterministic passage across any interval by `back` therefore leaves the microscopic mean curl unchanged. The intervening frame maps [transfer](../../Lean/Observables/ParitySchurRead.lean) and [pullLinear](../../Lean/Observables/ParityEarlyLift.lean) are transports along equalities. After identifying the equal spaces they are the identity.
* Write $C_j=\mathbb E\,\xi_j\xi_j^\mathsf T$. The last two theorems in [CommonCurl](../../Lean/Matching/CommonCurl.lean) identify precisely the high and terminal Gram matrices, including the factor $\beta$ from [scale_eq](../../Lean/Observables/ParitySchurSite.lean). For high indices the real-space noise law in [physicalFree](../../Lean/Observables/ParityJointSteps.lean) is the same Gaussian by [eval_origin](../../Lean/Observables/ParitySchurRead.lean). The proof works for singular $C_j$ and does not require translation invariance of any individual $C_j$.

By [CurlBounds](../../Lean/Observables/ParityTailGrid.lean) and the [high](../../Lean/Observables/ParityTailCancel.lean) and [terminal](../../Lean/Observables/ParityTailTerminal.lean) zero sums, with $s_j=\ell^j$,

$$
 |C_j(x,y)|\le C s_j^{-3}e^{-c|x-y|/s_j}\quad(j<m),\qquad
 |C_m(x,y)|\le C_v s_m^{-3},\qquad
 \sum_y C_j(x,y)=0 . \tag{6}
$$

The sum is for each separate face orientation and color, with the other indices fixed. We may put the same exponential in the terminal bound on enlarging $C_v$ since $N/s_m=16v$. No later limit varies $v$.

## 4. Identification of the four Wick integrals

Let $X,Y$ be the real symmetric matrices of the bare $00,01$ clovers on curl variables. They are the forms [tensor](../../Lean/Observables/ParityCloverFlux.lean) at the two sites of Section 1. Each is supported in a fixed neighborhood of its own center, with uniformly bounded entries and a bounded number of nonzero entries. The off-diagonal product is represented by the symmetric half-sum. First replace every reversed component by minus the representative component at its lower corner. To use the full ordered index set of [WickClosure](../../Lean/Matching/WickClosure.lean), extend the resulting $K,X,Y$ by zero on unused rows and columns. Every covariance in a cyclic trace is flanked by two such forms, so summing over the ordered indices gives the same trace as with the restricted covariances. Set

$$
 S_j=\sum_{i<j} C_i,\quad
 T(A,B,D')=\frac{gR^5}{4}\,8\mathrm{tr}(K B X A Y D'),\qquad
 F_j=T(S_j,S_j,S_j).
$$

The arguments of $T$ are respectively the $XY,HX,HY$ edges. We verify the four fields of [Grid.WickIdentities](../../Lean/Matching/WickPartition.lean), keeping their distinct centering conventions.

### The induction invariant

Use commuting indeterminates $h,x,y$ modulo $h^2=x^2=y^2=0$. Put $M=hK+xX+yY$. For a centered Gaussian $Z_S$ of covariance $S$, define the polynomial
$$
 \Phi_S(z)=\log \mathbb E\,\exp((z+Z_S)^\mathsf T M(z+Z_S)).
$$
Everything is a finite moment calculation. In particular no exponential moment estimate uniform in the mesh is required. We have
$$
 \Phi_S(z)=\sum_{p=1}^3\frac{2^{p-1}}p\mathrm{tr}((S M)^p)
       + z^\mathsf T(M+2MSM+4MSMSM)z . \tag{7}
$$
For a proof factor $S=BB^\mathsf T$ and use standard coordinates. Completing the square gives the log determinant $-\tfrac12\log\det(I-2B^\mathsf T M B)$ and the quadratic $z^\mathsf T(M+2MB(I-2B^\mathsf T M B)^{-1}B^\mathsf T M)z$. Expand to degree three. For each fixed array the same computation can first be made with sufficiently small real sources and then differentiated at zero. Only the identity matrix is inverted at zero.

Denote the coefficient of a monomial $I$ in (7) by $\phi_{I,S}$. Immediately before step $j$, on an input $A$, the seven [Gaussian state entries](../../Lean/FiniteLevel/ParityGaussianCarry.lean) have these values for $z=p_j A$:

| Entry | Value |
| --- | --- |
| $H,X,Y$ | $\beta^{-1}\phi_{I,S_j}(z)$ for $I=h,x,y$ |
| $HX,HY$ | $\beta^{-2}\phi_{I,S_j}(z)$ for $I=hx,hy$ |
| $XY$ | $\beta^{-2}(\phi_{xy,S_j}(z)-\phi_{xy,S_j}(0))$ |
| $HXY$ | $\beta^{-3}(\phi_{hxy,S_j}(z)-\phi_{hxy,S_j}(0))$ |

At $j=0$ this is [state](../../Lean/Observables/ParityHighStage.lean) by the exact bare forms, the representation of the quadratic in Section 2 and $p_0=\sqrt\beta D$. For the induction regard each source in (7) as divided by $\beta$. If $U$ is a polynomial with these seven entries, the coefficients of $\log\mathbb E_j e^U$ are, by expanding the logarithm and exponential,

* the three expectations,
* for each pair, the expectation of the old pair plus the covariance of its two single entries,
* for the triple, the expectation of the old triple, all three covariances of a single with the complementary pair, and the third cumulant of the singles.

These are [connected, raw and advance](../../Lean/FiniteLevel/ParityGaussianCarry.lean) before the new $XY,HXY$ subtractions. The old subtracted constants factor out of the exponential and hence subtract only from their own coefficients in the logarithm. In particular the old $XY$ subtraction cannot change the triple. Without the subtractions, Section 3 and independence give $\Phi_{S_j+C_j}(p_{j+1}A)$ exactly by iterated expectation. Subtracting the new $XY,HXY$ values at zero restores the table. The [carried recursion](../../Lean/Observables/ParitySchurList.lean) applies this update in precisely this order. At $j=m$ only the last evaluation at zero is made.

The coefficient $\phi_{hxy,S}(0)$ is $8\mathrm{tr}(K S X S Y S)$. Indeed the coefficient of the cubic trace is $4/3$ and the six permutations agree by rotation and transpose. The [mark scale](../../Lean/Observables/ParityReferenceGrid.lean) is $\alpha$ by `scale_eq`. The common physical factor is
$$
 \frac{\alpha^2}{d_u\beta^3}
 =\frac{R^6}{d_u\beta}=\frac{gR^5}{4}. \tag{8}
$$

### Outside the band and at the terminal scale

The scalar increment at $j$ is the raw triple at zero. By the induction it is $\beta^{-3}(\phi_{hxy,S_{j+1}}(0)-\phi_{hxy,S_j}(0))$. The [physical high contribution](../../Lean/Observables/ParityJointSum.lean) equals this increment times $\alpha^2/d_u$ by `schur_step`. Thus it is $F_{j+1}-F_j$, in particular for every $j$ outside the band. Exactly the same difference at $j=m$ equals [terminalCoeff](../../Lean/Observables/ParitySchurSum.lean) since the boundary uses the carried response with terminal Gaussian law. This proves the first two identities.

### The memory integral

For $j$ in the band $I=[w-b,w+b)$ set $A=C_j$ and $U=S_{j-n}$. The first term of [gaussianOld](../../Lean/Observables/ParityTraceEntry.lean) is $\alpha^2$ times the centered triple at input $j-n$ on the deterministically pulled-back $j$ noise. Its normalized mean curl is exactly $\xi_j$ by `common_input`. Taking the expectation of $4z^\mathsf T M U M U M z$ at $z=\xi_j$ gives $4\mathrm{tr}(M U M U M A)$. The six $hxy$ terms pair by transpose according to which edge is occupied by $A$. Hence after (8) this contributes
$$
 T(A,U,U)+T(U,A,U)+T(U,U,A).
$$

For the second part of `gaussianOld`, the [comparable clover](../../Lean/Observables/ParityReferenceScale.lean) carries $\alpha/\beta$ and is centered under the $j$ Gaussian in this product. The [inherited mixed mark](../../Lean/Observables/ParityEarlySigned.lean) is the difference at the pulled-back field and zero, with factor $\alpha/\beta^2$. Thus it has quadratic matrix $D_Y(U)=2(K U Y+Y U K)$ for the $hy$ mark or $D_X(U)$ for $hx$. Constants disappear against a centered clover. For real symmetric $B,D'$ and centered Gaussian covariance $A$, contraction gives
$$
 \mathrm{Cov}(Z^\mathsf T BZ,Z^\mathsf T D'Z)
   =2\mathrm{tr}(B A D' A).
$$
This follows from the three fourth-moment pairings after removal of the product of means, also for singular $A$ by factoring through standard coordinates. The library also checks the [standard-coordinate third cumulant](../../Lean/FiniteLevel/ParityWickTrace.lean). Taking $(B,D')=(X,D_Y(U)),(Y,D_X(U))$ gives respectively $T(A,A,U)$ and $T(A,U,A)$ with (8). These five terms give precisely [memoryValue](../../Lean/Observables/ParityTraceValue.lean). A lone old $XY$ edge does not occur here.

### The transported correction

Fix $j-n\le i<j$, put $B=C_i$, $V=S_{i-r}$. At $i$ the [prior Gaussian](../../Lean/Observables/ParityFieldPast.lean) uses the two mixed entries at $i-r$, transported without additional noise. The [extra pair](../../Lean/Observables/ParityFieldStep.lean) takes their covariances with the other clover and subtracts the same covariances at zero background. For quadratics $X,D'$ in a mean $z$ plus centered noise of covariance $B$, this difference is $4 z^\mathsf T X B D' z$. Indeed the quadratic-quadratic covariance cancels, the linear-quadratic terms are odd, and the linear-linear product gives this expression. For $D'=D_Y(V)$, averaging over $z=\xi_j$ gives
$$
 4\mathrm{tr}(X B D_Y(V) A)
 =8\mathrm{tr}(X B K V Y A)+8\mathrm{tr}(X B Y V K A).
$$
By rotation and transpose, applying (8) gives $T(A,B,V)+T(B,A,V)$. Here the $HY$ edge has covariance $V$ in both terms. Swapping the clovers puts $V$ on $HX$, giving $T(A,V,B)+T(B,V,A)$. See also `attach` in [WickMatrices](../../Lean/Matching/WickMatrices.lean). The two factors $\alpha$ come from `priorGaussian` and [oldPair](../../Lean/Observables/ParityFieldHalf.lean).

The [through recursion](../../Lean/Observables/ParityFieldRoll.lean) starts at zero. Each backward step adds this covariance difference once and pulls the other terms by the deterministic low lift. `common_input` keeps the final mean curl equal to $\xi_j$ in every term. Summation over $i$ therefore gives exactly [extraValue](../../Lean/Observables/ParityFieldTrace.lean), including the plus sign in [freeRemainder](../../Lean/Observables/ParityFieldBand.lean). This proves the fourth identity.

### Correspondence with the checked matrix statements

Write $P(B,D;U)=2(BUD+DUB)$ and $Z(U)=4\sum_{\sigma\in S_3}M_{\sigma(1)}U M_{\sigma(2)}U M_{\sigma(3)}$, with $(M_1,M_2,M_3)=(K,X,Y)$. These are `pair` and `tree` in [WickMatrices](../../Lean/Matching/WickMatrices.lean), the quadratic matrices of the pairs and triple from (7). More explicitly, after removing the common factor (8), the raw triple evaluated on a fresh Gaussian of covariance $A$ with prior $U$ is
$$
 8\mathrm{tr}(K A X A Y A)+
 2\sum_{(B,D,E)}\mathrm{tr}(B A P(D,E;U) A)+
 \mathrm{tr}(Z(U)A)
$$
where the sum uses the three cyclic permutations of $(K,X,Y)$. These are precisely the fresh third cumulant, the three single–pair covariances and the mean of the centered triple. This is `rawMoment` at both a high and a terminal step. For `oldMoment` keep the last trace and just the two summands with $B=X,Y$. For `addedMoment` take
$$
 \mathrm{tr}(P(X,P(K,Y;V);B) A)+
 \mathrm{tr}(P(Y,P(K,X;V);B) A),
 \qquad B=C_i .
$$
This last equality uses the symmetry of the outer trace against $A$. Thus the calculation gives the four fields of [`Integrated`](../../Lean/Matching/WickClosure.lean) for the same matrices and path, as well as its three symmetry conditions. The passage from these traces to the stated triangle expressions is checked by `increment`, `memory` and `correction`. The sums up to $S_j$ come from conditional Gaussian integration alone. An independent identification of $\sum_j C_j$ with the Maxwell covariance is unnecessary here.

## 5. Estimate of a single labeled contraction

By [wick_remainder and partition](../../Lean/Matching/WickPartition.lean) the actual $R_G$ is the sum of
$$
 W(a,c,e)=T(C_a,C_c,C_e),\qquad 0\le a,c,e\le m
$$
over exactly the [omitted labels](../../Lean/Observables/ParityScalarSum.lean). We estimate the absolute value before summing. Fixed shifts of a bounded number of sites in the clovers only affect constants because all $s_j\ge1$.

In the trace, $C_a$ goes between clovers and is at most $Cs_a^{-3}e^{-c_0 R/s_a}$ by (6). The remaining matrix product between the two clovers is $C_c K C_e$ up to transpose. Write $s=\min(s_c,s_e)$, $t=\max(s_c,s_e)$ and put the smaller leg at $x$ by transpose symmetry. Let $y$ denote the other endpoint. We show
$$
 |(C_c K C_e)(x,y)|\le C_\theta s^\theta(t+|x-y|)^{-2-\theta}. \tag{9}
$$

Use the zero sum in (6) to subtract $K(x-z')$ from $K(z-z')$, summing over $z,z'$ separately for each internal label. With $p=2+\theta\in(2,3)$, (5) implies
$$
 |K(v+h)-K(v)|\le C |h|^\theta
 \big[(1+|v|)^{-p}+(1+|v+h|)^{-p}\big].
$$
For $|h|\le(1+\min(|v|,|v+h|))/2$, telescope using (5), then bound the remaining $|h|^{1-\theta}$ by the smaller endpoint scale to that power. Otherwise use the size bound at both endpoints, dominated by the smaller distance.

Here is a weighted proof of (9) using [Convolution.convolution](../../Lean/Matching/CurlConvolution.lean). For a fixed choice of internal labels put $F(z)=C_c(x,z)$ and $G(z')=C_e(z',y)$ after ordering the two legs so that $s_c=s\le t=s_e$. Set
$$
 W_t(a)=(1+a/t)^p,\qquad
 B_t(a)=\mathbf1_{a<t}\left(1+\frac{t}{1+a}\right)^p .
$$
We need the following four bounds.
$$
 \begin{aligned}
 \sum_z |F(z)|\,C|x-z|^\theta W_t(|x-z|)&\le M_s=O(s^\theta),\\
 \sum_{z'} |G(z')| W_t(|z'-y|)&\le M=O(1),\\
 \sup_{z'} |G(z')| W_t(|z'-y|)&\le A_t=O(t^{-3}),\\
 \sup_z\sum_{z'} B_t(|z-z'|)&\le V_t=O(t^3).
 \end{aligned} \tag{10}
$$
Here $C$ is the Hölder constant. For the first two estimates group the distances into intervals $[js,(j+1)s)$ or $[jt,(j+1)t)$. Folded integer coordinates give at most $C(j+1)^3s^3$ or $C(j+1)^3t^3$ points, and $s\le t$ makes each remaining series bounded by a polynomial in $j+1$ times $e^{-c_0j}$. The supremum for $G$ follows by the same exponential bound. In the last estimate group by integer radius $a<t$. Each shell has at most $C(1+a)^2$ points and $B_t(a)\le (2t/(1+a))^p$ since $t$ is an integer. Thus $V_t\le C t^p\sum_{a<t}(1+a)^{2-p}\le C't^3$ because $p<3$. This argument also covers $t=1$.

Indeed write $u'=|x-z|$, $w'=|z'-y|$ and let $v'$ be either $|z-z'|$ or $|x-z'|$. In both cases $r'=|x-y|\le u'+v'+w'$. Consequently
$$
 \frac{(t+r')^p}{(1+v')^p}
 \le W_t(u')W_t(w')\big(2^p+B_t(v')\big).
$$
To check this, bound $t+r'$ by $(1+u'/t)(1+w'/t)(1+v'+t)$ and split at $v'=t$. Multiply the subtracted double sum by $(t+r')^p$, apply the Hölder bound and sum in $z'$ first. Each endpoint contributes at most $2^p M+A_t V_t$ times $W_t(u')$ before including the Hölder numerator. Summing over $z$ gives $2M_s(2^p M+A_t V_t)$ as a bound for the weighted absolute value. This is (9). The algebra, cancellation, and both weighted sums given (10) are checked in Lean. Only terms using the terminal covariance incur constants depending on $v$.

Let $h=\max(c,e)$ and $y_i=R/s_i=2\ell^{w-i}$. Combining the two legs and $R^5$ from (8) gives
$$
 |W(a,c,e)|\le Cg\, y_a^3 e^{-c_1 y_a}
       \ell^{-\theta|c-e|}\frac{y_h^2}{(1+y_h)^{2+\theta}}. \tag{11}
$$
The clover supports have bounded cardinality, so no factor $N^3$ is left. This is the point where the cancellation of each individual curl covariance is needed.

## 6. Uniform summation and the continuum limit

Put $q=\ell^{-\theta}$, $d_i=|i-w|$. Off the terminal label the first factor in (11) is bounded by $Cq^{2d_a}$, from exponential decay on the fine side and $3>2\theta$ on the coarse side. The last factor is bounded by $Cq^{d_h}$ since it is at most both $y_h^2$ and $y_h^{-\theta}$. This gives the nonterminal `exponent` of [scale_sum](../../Lean/Observables/ParityScalarSum.lean).

For terminal terms $a=m$ or $h=m$. If $a=m$, use $y_m^3\le 8\ell^{-3u}$ in the first factor and keep $q^{d_h+|c-e|}$. Otherwise $h=m$, so keep $q^{d_a+|c-e|}$ and extract $y_m^2=4\ell^{-2u}$. These give the two branches of `endExponent` with prefactor $C_v g\ell^{-2u}$. The absolute sum is at most
$$
 4\left(\frac4{1-q}\right)^3
       [ Cg(q^b+q^n+q^r)+C_v g\ell^{-2u} ]
$$
by `scale_sum` applied to the masked array. Here is the counting argument for this bound.

### Which triples occur and how to sum them

Sort $a,c,e$ into $k'\le i\le j$ with multiplicity. Write $h=\max(c,e)$ and $\delta=|c-e|$. By trilinearity, expanding $F_{j+1}-F_j$ selects precisely the triples with maximum $j$, even when the maximum occurs twice or three times. This counts each triple outside the band once, including $j=m$. For $j$ in the band there are three disjoint cases that contribute.

* If $i<j-n$, one edge has label $j$ and both other labels occur in $S_{j-n}$. The three placements of the new edge give the first three memory terms.
* If $i=j$ and $k'<j-n$, the last two memory terms select exactly $a\ne k'$. The old edge must touch the Wilson form.
* If $j-n\le i<j$ and $k'<i-r$, the transported terms select exactly $a\ne k'$. There are two choices for the old edge and two orders of the other edges. The unique intermediate label $i$ determines the summand of the transport.

Put $t_0=\min(b,n,r)$. Every contributing triple satisfies
$$
 d_a+d_h\ge t_0 \quad\text{or}\quad \delta\ge t_0 .
$$
Outside the band $j=\max(a,h)$ has $d_j\ge b$. In the first memory case the maximum is unique, so $|a-h|>n$. In the second the old edge and a maximal edge are the two Wilson edges, so $\delta>n$. In the transport case those two edges have labels $k'$ and $h\ge i$, so $\delta>r$.

A lower bound on the exponent alone would leave the number of triples uncontrolled. To sum without a factor depending on $m$, write $s_0=\max(t_0-d_a,0)$. In the first alternative,
$$
 2d_a+d_h+\delta\ \ge\ t_0+d_a+|d_h-s_0|+\delta .
$$
In the second it equals $t_0+d_a+(d_a+d_h)+|\delta-t_0|$. For fixed nonnegative integers $y,s$, $\sum_{x=0}^m q^{||x-y|-s|}\le4/(1-q)$ since each nonnegative exponent has at most four preimages. Fix the order of $c,e$ and sum over the smaller label, then $h$, then $a$. Each sum costs at most $4/(1-q)$, even though $s_0$ depends on $a$. Two orders and two alternatives give the stated factor since $q^{t_0}\le q^b+q^n+q^r$. For terminal terms, fixing $a=m$ or $h=m$ leaves only two geometric sums in each order. This proves (2).

There is no condition requiring the two earlier lengths to grow relative to each other or to the band. For the [library triangle criterion](../../Lean/Observables/ParityScalarTriangle.lean) use $\ell^{-2u}\le q^u$. In the notation of [WickClosure](../../Lean/Matching/WickClosure.lean), set $\rho=q$, $D=Cg$ and $F=C_vg$ with the constants from the single-term bounds. We have proved `pointwise` on all labels, before masking, for the very same $K,X,Y$ as in `Integrated`. Thus `pathEstimates` holds.

**The choice in Lean.** Take $\theta=1/2$. For every fixed $v$, absorb the terminal exponential in a common constant using $|x-y|/s_m\le 3\cdot16v$. Apply the same estimate with exponent $2d_a+d_h+|c-e|$ to every label. For $a=m$ this exponent includes $2u$ and for $h=m$ it includes $u$. In either case it is at least $u$ plus the required terminal exponent. The resulting bound $C_v g(q^b+q^n+q^r+q^u)$ suffices. The sharper $\ell^{-2u}$ in (2) is unnecessary for the formal argument. The [path estimate](../../Lean/Matching/WilsonSpatial.lean) uses the very same curl section in the initial matrices and in the spatial estimate.

Given $\varepsilon>0$, use (1) with $\varepsilon/2$. Increase the successive lower thresholds for $b,n,r,u$ so (2) is below $\varepsilon/2$. At each sufficiently large $u$, for every sufficiently large $w$ there is at least one allowed history by (1), and (2) holds on all of them. Thus for successively sufficiently large $u,w$,

$$
 |d_u^5 P_1(d_u)-G_{\mathrm{cen}}(u,w)|<\varepsilon .
$$

This gives `leadingMatch`. The [proved strict Gaussian margin](../../Lean/Observables/ParitySurvival.lean) and [leadingMatch.signal](../../Lean/Observables/ParityScalarSignal.lean) imply the strict sign and distinction from pure YM3 without the numerical slope calculation.

For the number, the [centered calculation](ODD-COEFFICIENT.md#first-refine-the-mesh-then-shorten-the-separation) gives $E\to-1/(4\pi)$ and $K_{\mathrm{line}}\to1/(4\pi)$ after mesh refinement and then $d/L\to0$. Here $K_{\mathrm{line}}$ is the scalar Fourier line, distinct from the kernel in (5). The [degree calculation](ODD-COEFFICIENT.md#normalization-of-the-wilson-slope) gives slope $1/\pi$. The two pairings per color yield
$$
 6\left(-\frac1{4\pi}\right)\frac{g}{4\pi}
       \left(\frac1{4\pi}\right)=-\frac{3g}{32\pi^3}.
$$
For each tolerance first choose $u$ large enough to approximate the limiting number after mesh refinement. For that $u$, take $w$ large enough for both finite-mesh approximations. The continuum term is independent of $w$, so the triangle inequality gives its limit. This is also the implication checked in [opposite_limits](../../Lean/Matching/FixedCubeMatching.lean). The [exact reversal and pure-zero identities](../../Lean/Observables/ParityClover.lean) give the other two levels. $\square$

## Verification boundary

[PhysicalParity.lean](../../Lean/Matching/PhysicalParity.lean) proves the complex limit directly for `Continuum.correlation`. The only input is $g>0$. The block size, cube range and lower bound on $v$ occur **in the conclusion**. [ContinuumSignature.lean](../../Lean/Matching/ContinuumSignature.lean) also includes the matching estimate and the strict sign statement. The proof uses the actual paths throughout. The following guide identifies intermediate results that discharge the hypotheses of earlier reductions.

| Step | Lean proof |
| --- | --- |
| Signed comparison (1) and covariance bounds for one choice of scheme | [fixed_cube_gaussian](../../Lean/Observables/ParityScalarCompare.lean), [expanded inputs](../../Lean/Matching/PathInputs.lean) |
| Formula (3), including the seam and the fourth moment | [DiracEntryDecay](../../Lean/Matching/DiracEntryDecay.lean), [VertexBounds](../../Lean/Matching/VertexBounds.lean), [BubbleTrace](../../Lean/Matching/BubbleTrace.lean), [WilsonColumns](../../Lean/Matching/WilsonColumns.lean) |
| Curl section, ordered columns and the four convolutions | [CurlSection](../../Lean/Matching/CurlSection.lean), [WilsonConvolution](../../Lean/Matching/WilsonConvolution.lean) |
| Polynomial expansion, range and Fourier sum for (4) | [LaplacianShell](../../Lean/Matching/LaplacianShell.lean), [GreenRange](../../Lean/Matching/GreenRange.lean), [BandVolume](../../Lean/Matching/BandVolume.lean), [GreenDecay](../../Lean/Matching/GreenDecay.lean) |
| Formula (5) and the weighted half-Hölder inequality | [HessianConvolution](../../Lean/Matching/HessianConvolution.lean), [PhaseDecay](../../Lean/Matching/PhaseDecay.lean), [PhaseHolder](../../Lean/Matching/PhaseHolder.lean), [WilsonRegularity](../../Lean/Matching/WilsonRegularity.lean) |
| Realization of (6) and Gaussian moments along a path | [CommonCurl](../../Lean/Matching/CommonCurl.lean), [PathCovariance](../../Lean/Matching/PathCovariance.lean), [WickShift](../../Lean/Matching/WickShift.lean), [WickHistory](../../Lean/Matching/WickHistory.lean) |
| The four integrals and their actual matrices | [WickMemory](../../Lean/Matching/WickMemory.lean), [WickRoll](../../Lean/Matching/WickRoll.lean), [IntegratedHistory](../../Lean/Matching/IntegratedHistory.lean), [BareHistory](../../Lean/Matching/BareHistory.lean) |
| Trace recursion, partition including ties and terminal indexing | [WickMatrices](../../Lean/Matching/WickMatrices.lean), [WickClosure](../../Lean/Matching/WickClosure.lean), [WickPartition](../../Lean/Matching/WickPartition.lean) |
| The four estimates (10), cancellation and (9) | [PeriodicBump](../../Lean/Matching/PeriodicBump.lean), [CovarianceSum](../../Lean/Matching/CovarianceSum.lean), [CurlConvolution](../../Lean/Matching/CurlConvolution.lean), [PeriodicContraction](../../Lean/Matching/PeriodicContraction.lean) |
| Labeled bound, terminal treatment and summation | [TrianglePrice](../../Lean/Matching/TrianglePrice.lean), [WilsonSpatial](../../Lean/Matching/WilsonSpatial.lean), [scale_sum](../../Lean/Observables/ParityScalarSum.lean) |
| Matching and strict signs independent of the coefficient calculation | [fixed_cube_parity](../../Lean/Matching/ContinuumParity.lean) |
| $s=1/\pi$ and the two centered lines | [WilsonSlopeValue](../../Lean/Matching/WilsonSlopeValue.lean), [CenteredSums](../../Lean/Matching/CenteredSums.lean), [CenteredValue](../../Lean/Matching/CenteredValue.lean) |

The [verification record](MATCHING-VERIFICATION.md) describes how to compile and replay the proof. The [source audit](PARITY-AUDIT.md) explains the convention and indexing checks raised during the independent paper review. The finite numerical tests supply no hypotheses.
