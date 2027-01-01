# The leading parity-odd coefficient of the mixed clover pair

Write $g=g_3^2>0$. On a cube of side $L$, put the $00$ clover a positive time $d$ ahead of the $01$ clover at the same spatial position. Use the [field normalization](../INTRODUCTION.md#the-six-local-fields-and-their-normalization) of this project. Define

$$
 P_k(d)=\mathrm{Im}\langle Q_{00}(\tfrac d2 e_2) Q_{01}(-\tfrac d2 e_2)\rangle_k.
$$

The shear mean vanishes. This is a connected correlation. In the [constructed continuum theory](../../Lean/Observables/ParityClover.lean) the full pair is purely imaginary, $P_{-k}=-P_k$ and $P_0=0$ for **every** positive coupling. The nonzero value at one separation therefore distinguishes this observable from pure YM3 even after a coupling change.

**Coefficient.** With the mesh removed first, on the short-distance sequences of [the fixed-cube theorem](FIELD-MATCHING.md#scales-and-quantifiers),

$$
 \lim_{d/L\to 0} \frac{d^5P_{\pm1}(d)}{g}
   =\mp\frac{3}{32\pi^3}.
$$

**Verification.** The [continuum theorem](../../Lean/Matching/PhysicalParity.lean) proves this value for the normalized gauge integral. Its inputs include [signed matching](../../Lean/Matching/ContinuumParity.lean), [the degree integral](../../Lean/Matching/WilsonSlopeValue.lean) and the [centered calculation](../../Lean/Matching/CenteredValue.lean), all proved on the same branch. The [paper proof](PARITY-PROOF.md) connects these steps. This note gives the geometric and direct proofs of the degree integral, followed by the ordered and joint limits of the centered sums. The last section is an independent numerical check of Gaussian quantities only.

At tree level the three color components contribute as three independent Maxwell–Chern–Simons fields with linearized gauge transformations. The coefficient counts the colors but does not probe the SU(2) structure constants. An [independent test of the non-Abelian interaction](../INTRODUCTION.md#a-parity-odd-continuum-observable) would require more information, such as a controlled correction beyond tree level. Even a free gauge field can have nonzero connected correlations of composite clovers.

## Normalization of the Wilson slope

For fermion momentum $p$ let $c_i=\cos p_i$, $b_i=\sin p_i$, $a=2-\sum_i c_i$. The [Wilson symbol](../../Lean/FiniteLevel/SlopeSymbol.lean) has squared norm

$$
 M=a^2+\sum_i b_i^2=1+2\sum_{i<j}(1-c_i)(1-c_j)\ge1.
$$

The [slope](../../Lean/FiniteLevel/SlopeSign.lean) uses the [radial integrand](../../Lean/FiniteLevel/SlopeFormula.lean) and [Jacobian](../../Lean/FiniteLevel/SlopeJacobian.lean)

$$
 s=\frac{-4}{(2\pi)^3}\int_{\mathbb T^3}\frac{J}{M^2}\,d^3p,\qquad
 J=a\prod_i c_i-\sum_i b_i^2\prod_{j\ne i}c_j.
$$

Orient the momentum torus by $(p_0,p_1,p_2)$ and $S^3$ by the volume form $\det[y,v_0,v_1,v_2]$. Put $Y=(a,b_0,b_1,b_2)$ and $y=Y/\sqrt M$. In $\det[y,\partial_0 y,\partial_1 y,\partial_2 y]$ all derivatives of the normalizing factor drop out. The determinant is $J/M^2$. The only preimage of $(-1,0,0,0)$ is $p=0$ modulo periods. Indeed all sines must vanish and any component equal to $\pi$ makes $a$ positive. The determinant at zero is $-1$, so this is a regular value of degree $-1$. By integration of the pullback, the integral is $-2\pi^2$ and **$s=1/\pi$**. This fixes the sign for the determinant convention in this repository.

### A direct integral proof of the slope

The [formal proof](../../Lean/Matching/WilsonSlopeValue.lean) uses the following argument, which needs no degree theorem. Scale all three sines by $T>0$, leaving $a$ unchanged. Write $B=\sum b_i^2$, $M_T=a^2+T^2B$ and $\rho_T=T^3 J/M_T^2$. The denominator is positive everywhere since $M_1\ge1$. On any compact subinterval of $T>0$ this lower bound is uniform. Direct differentiation gives

$$
 \partial_T\rho_T
 =\frac{T^2(3a^2-T^2 B)J}{M_T^3}
 =\sum_i\partial_{p_i}
   \left(\frac{T^2 a b_i\prod_{j\ne i}c_j}{M_T^2}\right).
$$

Indeed $\partial_i M_T=2 b_i(a+T^2 c_i)$. Putting the three derivatives over a common denominator gives the middle expression. The flux in each coordinate vanishes at $\pm\pi$. Thus the integral over the cube is [constant in $T$](../../Lean/Matching/ScaleInvariant.lean), by differentiation under the integral and the divergence theorem.

Fold the three periods at $\pm\pi/2$. This gives [eight copies](../../Lean/Matching/EightCorners.lean) of $[-\pi/2,\pi/2]^3$ up to null sets. In a copy indexed by $\sigma_i=\pm1$, $\cos p_i=\sigma_i\cos q_i$ and $\sin^2 p_i=\sin^2 q_i$. Put $a_\sigma=2-\sum_i\sigma_i$. In that copy change variables to $x=Tq$ and extend the integrand by zero outside the dilated box. As $T\to\infty$ the Jacobian $T^{-3}$ cancels the numerator's $T^3$, and the [pointwise limit](../../Lean/Matching/CornerZoom.lean) is
$$
 \frac{a_\sigma\prod_i\sigma_i}{(a_\sigma^2+|x|^2)^2}.
$$

For $T\ge1$, $M_T\ge1$ and $4T^2\sum_i\sin^2 q_i\ge |x|^2$ since $|\sin q|\ge |q|/2$ on this interval. Hence $1+|x|^2\le5 M_T$, and the folded $J$ is uniformly bounded. The [majorant](../../Lean/Matching/CornerMajorant.lean) is $C(1+|x|^2)^{-2}$. Its integral for $C=1$ is
$$
 4\pi\int_0^\infty \frac{r^2}{(1+r^2)^2}\,dr
 =2\pi\left[\arctan r-\frac{r}{1+r^2}\right]_0^\infty=\pi^2 .
$$
Dominated convergence and rescaling $x$ by $|a_\sigma|$ now give $\pi^2\mathrm{sgn}(a_\sigma)\prod_i\sigma_i$ per copy. With zero, one, two and three negative signs the [signed multiplicities](../../Lean/Matching/CornerDensity.lean) are $-1,-3,+3,-1$. Their sum is $-2$. This proves the integral $-2\pi^2$ and the same normalization $s=1/\pi$.

## Two lattice lines

In this section $n=d/a_{\mathrm{mesh}}$ counts lattice intervals and $N=L/a_{\mathrm{mesh}}$. Write $t=n/N=d/L\le1/8$ and take $n\ge2$. Here $t$ denotes the whole separation in periods. The two marked times in the geometry are $\pm t/2$ modulo the period. The [Gaussian contraction](../../Lean/FiniteLevel/ParityGaussian.lean) and [centered multiplier](../../Lean/FiniteLevel/ParityOddLine.lean) give

$$
 G_{\mathrm{cen}}=6E\,\frac{g s}{4}\,K,\qquad
 E=n^3\mathrm{Re}\mathrm{Cov}(B_0(n e_2),B_0(0)),\qquad
 K=n^2 T_N[F]\,(n).
$$

Here $B_0$ is the linear clover curl in one color and $F$ is the product of the three averaging filters in the [common Fourier line](MATCHING.md#the-common-fourier-line). The factor six counts two pairings in each of three colors. $K$ here is a scalar.

Use folded transverse indices $q=(q_0,q_1)$, one representative per residue with $|q_i|\le N/2$. For $q\ne0$ set

$$
 \begin{gathered}
 \omega_i=4\sin^2(\pi q_i/N),\qquad f_i=1-\omega_i/4,\qquad p=\omega_0+\omega_1,\\
 r=2\mathrm{arsinh}(\sqrt p/2),\quad
 D=\sqrt{p(p+4)},\qquad U_\pm=\frac{e^{-nr}\pm e^{-(N-n)r}}{1-e^{-Nr}}.
 \end{gathered}
$$

Summing the time momentum gives

$$
 \begin{aligned}
 E&=-t^3-t^2\sum_{q\ne0}
       n\omega_0 f_1(1+p/4)\frac{U_+}{D},\\
 K&=t^2(1/2-t)+t^2\sum_{q\ne0} f_0 f_1(1+p/4)\frac{U_-}{2}.
 \end{aligned}
$$

To see both contact terms, write the [even line](../../Lean/FiniteLevel/CurlMoment.lean) multiplier as $f_1 f_2(1-\omega_0/(p+\omega_2))$ away from zero. The polynomial part has no Fourier coefficient at separation $n$, except that deleting the full zero mode costs $t^3$. In the resolvent use $f_2/(p+\omega_2)=(1+p/4)/(p+\omega_2)-1/4$. The periodic Green function is $U_+/D$ by summing the images of $e^{-r|n|}/D$. The [centered difference](../../Lean/FiniteLevel/ParityGreen.lean) in the odd line takes the half difference at $n-1,n+1$, giving $U_-/2$ since $D=2\sinh r$. The local terms vanish for $2\le n\le N-2$. At $q=0$ take $p\downarrow0$ in the difference. The time zero mode is killed for every $p>0$ and the limit is $1/2-t$.

## First refine the mesh, then shorten the separation

At fixed $t$ put $\xi=2\pi t q$, $R=|\xi|$. For each $q\ne0$,

$$
 nr\to R,\quad Nr\to R/t,\quad
 \frac{n\omega_0}{D}\to\frac{\xi_0^2}{2R},\qquad
 U_\pm\to V_\pm=\frac{e^{-R}\pm e^{-(1/t-1)R}}{1-e^{-R/t}}.
$$

The filters and $1+p/4$ tend to one. Extend each summand by zero outside the folded grid. The folded sine bounds give $r\asymp |q|/N$ and $n\omega_0/D\le C R$, uniformly since $0\le p\le8$. Also $Nr\ge c|q|$ and $N-n\ge n$. Each summand is bounded by $C(1+R)e^{-cR}$, summable for fixed $t>0$. Dominated convergence gives the two infinite sums with these replacements and the same zero-mode terms.

For $t\downarrow0$, the image corrections $|V_\pm-e^{-R}|$ are at most $C e^{-c|q|}$ for $q\ne0$ since $R/t=2\pi|q|$ and $1-t\ge7/8$. Their contribution is $O(t^2)$ even with the extra factor $R$ in the even line. Both explicit zero-mode terms vanish. What remains is a Riemann sum with spacing $2\pi t$ in each coordinate. Extend the first integrand continuously by zero at the origin. Uniform exponential tails follow by counting grid points in unit annuli, at most $C(j+1)t^{-2}$ in $j\le R<j+1$. Polar integration gives

$$
 E\to-\int_{\mathbb R^2}\frac{\xi_0^2}{2R}e^{-R}\frac{d^2\xi}{(2\pi)^2}
     =-\frac1{4\pi},\qquad
 K\to\int_{\mathbb R^2}\frac{e^{-R}}{2}\frac{d^2\xi}{(2\pi)^2}
     =\frac1{4\pi}.
$$

Thus $G_{\mathrm{cen}}/g\to-3/(32\pi^3)$. The [regulator limit](../../Lean/Observables/ParityRegulatorMatch.lean) gives the same answer for $G_W/g$ in this order. Mesh thresholds may depend on the physical separation. No joint limit estimate is needed for [leadingMatch.coefficient](../../Lean/Observables/ParityScalarTarget.lean).

### Joint limit for the centered calculation

Lean uses a stronger convergence statement for the **centered** model. Put $H=N/n\in\mathbb N$. Let $H,n\to\infty$ independently. In the application $H=8v\ell^u$ and $n=2\ell^w$. No joint convergence of the interacting integral is used.

Take the unique folded representatives $-N\le2q_i<N$. On the tile $q/H+[0,1/H)^2$ assign the corresponding summand without the factor $t^2=H^{-2}$. Extend by zero outside the grid. Use the positive magnitude of the even line, and average the summands with their two transverse coordinates exchanged. This replaces $\omega_0 f_1$ by $A=(\omega_0 f_1+\omega_1 f_0)/2$. The [exact integrals](../../Lean/Matching/CenteredSums.lean) of these two step functions are $-E-H^{-3}$ and $K$. The deleted even zero mode accounts for $H^{-3}$. At zero transverse momentum the even summand is zero. The odd summand is bounded by three, uniformly, by continuity of the finite centered difference as the screening mass decreases to zero. In fact the quotient in $U_-$ lies in $[0,1]$ and $p\le8$.

For fixed $x\ne0$ the [selected tile](../../Lean/Matching/TileCover.lean) eventually exists and $q/H\to x$. Write $R=2\pi |x|$ and $z=1+p/2-\sqrt{p^2+4p}/2$. The [scaled symbol](../../Lean/Matching/PlanarScaling.lean) satisfies $n^2p\to R^2$, $nD\to2R$, $n^2 A\to R^2/2$. Thus $n(z-1)\to-R$. Since $1-1/z\le\log z\le z-1$, we obtain $n\log z\to-R$, $z^n\to e^{-R}$ and $z^N,z^{N-n}\to0$. The [limits of the summands](../../Lean/Matching/PlanarLines.lean) are
$$
 \frac{R}{4}e^{-R},\qquad \frac12 e^{-R}.
$$

Here is one uniform domination argument. For $0<p\le8$,
$D\ge 2\sqrt p$ and $D\ge p+\sqrt p/2$ by squaring. Hence $z\le e^{-\sqrt p/4}$. Away from the zero mode the folded sine inequality gives $N\sqrt p\ge4$, so $1-z^N\ge1-e^{-1}\ge1/2$. Set $w_0=n\sqrt p$. Since $N\ge4n$ eventually, $z^{N-n}\le z^n$. Using $A\le p$ and $1+p/4\le3$, the even magnitude is bounded by $12w_0 e^{-w_0/4}$, the odd by $3e^{-w_0/4}$. The zero-mode bound fits their sum. On each tile $\|x\|_\infty\le w_0+1$, from $16(q_i/N)^2\le\omega_i$. Consequently both step functions are bounded by the [integrable envelope](../../Lean/Matching/PlanarEnvelope.lean)
$$
 (12w_0+3)e^{-w_0/4}\le 96e^{1/8}e^{-\|x\|_\infty/8}.
$$
The [two radial integrals](../../Lean/Matching/PlanarIntegral.lean) are $\frac1{2\pi}\int_0^\infty R^2e^{-R}\,dR/4$ and $\frac1{2\pi}\int_0^\infty R e^{-R}\,dR/2$. Each is $1/(4\pi)$. This proves the two line limits by dominated convergence. The [joint prediction](../../Lean/Matching/CenteredValue.lean) follows by multiplying the lines with the slope and the factor six. A joint threshold in $H,n$ supplies the successive thresholds in $u,w$ used by [the continuum theorem](../../Lean/Matching/ContinuumSignature.lean).

## Reproducing the finite calculation

Run `make parity-coefficient` with a C++17 compiler. The [program](../../Tests/Finite/check_parity_coefficient.cpp) evaluates the full antiperiodic bubble $A_N$ from the [Wilson Hessian](MATCHING.md#the-common-fourier-line). If $r=p+k$ and bars denote arithmetic means at the two momenta, then $c_i(p)\bar c_i+b_i(p)\bar b_i=(1+\cos k_i)/2=f_i(k)$. For $I=\{0,1,2\}$ put

$$
 C_S(k)=\frac1{N^3}\sum_p \frac{\prod_{i\in S}\bar c_i}{M(p) M(p+k)}.
 \qquad
 A_N(k)=-8C_I(k)+4\sum_{i\in I}f_i(k) C_{I\setminus\{i\}}(k).
$$

Expanding the bars gives correlations of functions $\prod_{i\in S'}c_i/M$. Their Fourier coefficients follow from the half-shifted cosine transform of $1/M$ by nearest-neighbor averaging for each cosine. They are even in each coordinate and antiperiodic in the dual index. The products are periodic, so an ordinary cosine transform recovers the correlations. This evaluates the sum at all transfers without looping over all pairs of three-dimensional momenta on the larger grids.

The direct six-dimensional summation using the original numerator agrees at every transfer to within $4\times10^{-15}$ on $8^3,16^3$. For $N=64,128,256$, $A_N(0)$ agrees with $1/\pi$ within $10^{-11}$. The code also checks the three-dimensional Fourier sums for $E,K$ against their two-dimensional Green function expressions. All 15 tested Wilson responses are negative. At fixed $d/L=1/8$ the results per unit coupling are

| $N$ | $n$ | $G_W/g$ | $G_{\mathrm{cen}}/g$ |
| ---: | ---: | ---: | ---: |
| 16 | 2 | −0.00478081847 | −0.00548997788 |
| 32 | 4 | −0.00468292165 | −0.00468456516 |
| 64 | 8 | −0.00339141442 | −0.00338907647 |
| 128 | 16 | −0.00312704425 | −0.00312693271 |
| 256 | 32 | −0.00306774072 | −0.00306773431 |

On the last grid the two columns agree to about two parts per million. The Wilson value is still about 1.46% larger in magnitude than the predicted short-distance coefficient. To separate the effects of the mesh and the period, the program evaluates the transverse sums **after** mesh refinement using $V_\pm$.

| $d/L$ | Mesh limit of $G_{\mathrm{cen}}/g$ | Relative excess in magnitude over $3/(32\pi^3)$ |
| ---: | ---: | ---: |
| 1/8 | −0.003048462026 | 0.823% |
| 1/16 | −0.003026684963 | 0.103% |
| 1/32 | −0.003023968324 | 0.0128% |
| 1/64 | −0.003023629683 | 0.00160% |
| 1/128 | −0.003023587393 | 0.000200% |

Enlarging the transverse square cutoff from $8/t$ to $10/t$ changes each line by less than $10^{-12}$. These are floating-point checks on convenient dyadic grids. They do not sample the signed measure or evaluate the omitted Gaussian contractions on the odd-block histories used in the proof.
