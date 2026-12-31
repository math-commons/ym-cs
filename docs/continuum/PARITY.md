# Detecting the signed level with two clovers

**Status.** [The continuum theorem](../../Lean/Matching/PhysicalParity.lean) proves the leading parity-odd coefficient at levels $0,\pm1$ for the full normalized integral on small fixed cubes. [The strict signs](../../Lean/Matching/ContinuumParity.lean) already follow before evaluating the numerical coefficient. The [paper proof](PARITY-PROOF.md) and [check record](MATCHING-VERIFICATION.md) describe the completed argument. The criteria below record the earlier route.

The [matching report](MATCHING.md) distinguishes the actual Wilson Hessian, the centered model and the interacting response.

## One fixed separation suffices

Take a cube of physical side $L$ with the same reference side. Use axes $0,1,2$ with axis 2 as Euclidean time. Place the 00 clover at time fraction $t$ and the 01 clover at $1-t$ at the same spatial point. For $0<t<1/4$ the oriented separation through the seam is $d=2tL$. Write

```math
C_k(d)=\langle Q_{00}(tL e_2) Q_{01}((1-t)L e_2)\rangle_k,
\qquad P_k(d)=\mathrm{Im}\,C_k(d).
```

The 01 mean vanishes, so this is a connected correlation. [ParityClover](../../Lean/Observables/ParityClover.lean) uses inversion, a half turn about axis 0, and translation on a common mesh. It proves that $C_k$ is purely imaginary, $C_{-k}=-C_k$ and $C_0=0$ for every positive coupling. Write $G_{ij}$ for the real part of the reflected pair of two copies of $Q_{ij}$ at these same positions. Both labels are even under time reflection. Positivity of the two-by-two reflection form gives

```math
P_k(d)^2\le G_{00}(d)G_{01}(d).
```

Thus $P_1(d)<0$ for one such pair would give $G_{01}(d)>0$, separate the correlation from pure Yang–Mills at any coupling and distinguish the two orientations of level one.

## A signed cutoff integral

Let $x,y$ be the two lattice sites in this order. With the [regulator conventions](../INTRODUCTION.md#lattice-weight-and-the-meaning-of-the-level), put

```math
I_a(x,y)=\int e^{-\beta W(U)}\,\mathrm{Im}(\det D_W(U))\,
     \mathrm{Re}(Y_{00}(x))\,\mathrm{Re}(Y_{01}(y))\,dU .
```

[The exact identity](../../Lean/Observables/ParityIntegral.lean#L73) is $P_{1,a}=I_a/(a^6 Z_1)$. Both reference counterterms cancel because the 01 one-point function vanishes on every rectangular lattice. The denominator is strictly positive. There is no division by the determinant.

[The criterion](../../Lean/Observables/ParityIntegral.lean#L102-L135) is equivalent to the desired strict sign. Some $\delta>0$ must satisfy

```math
I_a(x,y)\le -\delta a^6 Z_1
```

on meshes arbitrarily close to the same continuum configuration. Here closeness includes the mesh spacing, all three physical periods and the lifted point coordinates. It suffices to use a single refinement sequence with this margin. A negative value on just one mesh would allow a zero continuum limit.

## A shorter route if only the sign is needed

[ParityGrid](../../Lean/Observables/ParityGrid.lean) fixes any integer $m\ge1$. At refinement $j$ put

```math
n=2(j+1),\qquad N=8mn,\qquad a=L/N,\qquad d=na=L/(8m).
```

Use $N$ sites in each direction, with the 00 insertion at time index $n/2$ and the 01 insertion at $N-n/2$. Their positions are exact at every refinement. The [grid criterion](../../Lean/Observables/ParityGrid.lean#L125) says that the strict signal at $d$ is equivalent to having $d^5 P_{1,a}\le -\delta$ for some fixed $\delta>0$ at arbitrarily large $j$ on **this single sequence**.

For these same integers use the actual [finite transverse curl covariance](../../Lean/FiniteLevel/CurlAxial.lean) to define the even line $E_j=n^3\,\mathrm{Re}\,C^{\mathrm{free}}_{00}(N,n)$. The [finite Fourier identity](../../Lean/FiniteLevel/CurlMoment.lean) and a [positive sum over a strip of modes](../../Lean/FiniteLevel/AxisPair.lean) give

```math
E_j\le -\mu,\qquad \mu=\frac{e^{-12}}{12\cdot8^3}>0.
```

## A sign proof for the free Wilson response

The alternating derivative of the [spin bubble](../../Lean/FiniteLevel/SlopeVertex.lean) reduces to an integral over the Brillouin cube. Write $x,y,z$ for the cosines of the three momenta, and set

```math
D=7-4(x+y+z)+2(xy+yz+zx),\qquad N=2xyz-xy-yz-zx .
```

The free gap gives $D\ge1$. Although $N$ changes sign, [SlopeSign](../../Lean/FiniteLevel/SlopeSign.lean) proves

```math
s=-\frac{4}{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{N}{D^2}\,d^3q >0 .
```

To see why, take $F_0=\sin(q_0)(3+y+z-yz)/D$ and cyclically permute the axes for $F_1,F_2$. Each normal component vanishes on the corresponding faces. Adding the divergence to $16N/D^2$ leaves its integral unchanged. After multiplication by $D^2$, the sum is at most $-1$. The [polynomial identity](../../Lean/FiniteLevel/SlopeSign.lean#L26-L68) proves this by expanding the difference from the upper bound in products of nonnegative factors $1\pm x$, $1\pm y$, $1\pm z$. The divergence theorem then gives the strict integral sign.

The equality of $s$ with the normalized alternating bubble derivative is unconditional. The [generic criterion for a specified Hessian](../../Lean/FiniteLevel/SlopeSign.lean#L219) assumes transversality and equality with the bubble on distinct axes. The axis calculation below bypasses that assumption. The [direct integral argument](ODD-COEFFICIENT.md#a-direct-integral-proof-of-the-slope) proves $s=1/\pi$ in [Lean](../../Lean/Matching/WilsonSlopeValue.lean).

## Opposite momenta for the specified axes

For the bubble with link directions 0 and 1 and momentum along axis 2, one can bypass the transversality assumption. [Momentum reversal](../../Lean/FiniteLevel/ParityAxis.lean) reverses the order of the three spin factors under the trace and gives a minus sign. This uses the adjugate of a two-by-two matrix. Cyclicity then identifies the integrated 021 entry with the negative of the alternating projection.

Concretely, let $G$ be the free Wilson inverse, $V_i$ its Dirac vertex $\partial_i D_W$, and $K(t)$ the real part of the following normalized spin bubble with the color factor two,

```math
\frac{2}{(2\pi)^3}\int_{[-\pi,\pi]^3}
\mathrm{tr}\big(G(q)V_0(q)G(q+t e_2)V_1(q)\big)\,d^3q .
```

[The momentum derivative](../../Lean/FiniteLevel/ParityMomentum.lean) can be passed through the integral. Lean proves $K'(0)=-s$ and, for all sufficiently small positive $t$,

```math
K(t)-K(-t)<-ts<0.
```

Here $t$ measures external momentum. The sign refers to this ordered two-vertex expression. Its relation to the two-clover observable requires a comparison with the signed gauge integral.

## What survives a restriction to small plaquettes

Write $g=g_3^2$ and $\beta=4/(ag)$. For any fixed nonnegative integer $p$, use the [soft cutoff](../../Lean/FiniteLevel/SoftCap.lean) on **every** plaquette. The defect of a plaquette $V$ is $1-\mathrm{Re}\,\mathrm{tr}(V)/2$. Set

```math
r_p=(216+8p)\frac{\log\beta}{\beta},\qquad
\chi_p(U)=\prod_{\text{plaquettes }V}\left(1-
\max\left(0,\min\left(1,\frac{\mathrm{defect}(V)-r_p}{r_p}\right)\right)\right).
```

Write $I_a^\chi$ for the same signed numerator with the factor $\chi_p$ inserted. The [source estimate](../../Lean/Observables/ParityCap.lean) controls the integral of the discarded term. It uses the reflection estimate for products of bounded link functions and the expansion of the two clovers. It preserves cancellations by taking the absolute value after integration. For all sufficiently fine grids,

```math
\left|\frac{d^5(I_a^\chi-I_a)}{a^6 Z_1}\right|
\le 6\cdot32768^2\,d^5\left(\frac{g}{4}\right)^6\beta^{-4p-2}.
```

In this [bound](../../Lean/Observables/ParityWeak.lean#L55), $Z_1$ is the original partition function. Increasing $p$ changes the cutoff. The statement gives a family of estimates with one fixed $p$ at a time.

The real part $Z_1^\chi$ of the restricted partition function satisfies $Z_1^\chi/Z_1\to1$. In particular it is eventually positive. Hence [the same continuum limit](../../Lean/Observables/ParityNormalization.lean) is obtained with the restriction on both numerator and denominator,

```math
W_{m,j}=\frac{d^5 I_a^\chi}{a^6 Z_1^\chi}\ \longrightarrow\ d^5 P_1(d).
```

On the support where $\chi_p\ne0$, every plaquette defect is at most $2r_p$, the determinant is nonzero and the [inverse norm](../../Lean/FiniteLevel/CapInverse.lean) is at most $\sqrt{2}$ on sufficiently fine grids. These facts allow local expansions involving the inverse. Small plaquettes alone do not put the links in one chart near the identity, or control the total phase.

## The Gaussian comparison on the same grid

For momentum components $q_i=2\pi k_i/N$ write $f_i=\cos^2(q_i/2)$ and $\omega=4\sum_i\sin^2(q_i/2)$. With the positive Wilson slope $s$ above, use the comparison line

```math
B_j=\frac{gs}{4}\frac{n^2}{N^3}\sum_q
    \frac{\sin(n q_2)\sin(q_2) f_0 f_1 f_2}{\omega(q)}.
```

The zero vector contributes zero. The symbol contains the centered time derivative and one averaging filter per axis. It represents the leading Chern–Simons term. The [full Wilson calculation](MATCHING.md#mesh-limit-proof) proves that the scaled difference tends to zero for each fixed $m$.

Here is how Lean proves a positive bound despite the oscillating summand. At fixed transverse squared frequency $u=4\sin^2(q_0/2)+4\sin^2(q_1/2)>0$, write $\rho=1+u/2-\sqrt{u^2+4u}/2$. The [normalized time sum](../../Lean/FiniteLevel/ParityGreen.lean) without $f_0f_1$ is

```math
\frac{1+u/4}{2}\frac{\rho^n-\rho^{N-n}}{1-\rho^N}\ge\frac{\rho^n}{4}
\qquad(2\le n,\ 4n\le N).
```

At $u=0$ the difference cancels the constant mode. Continuity extends the lower bound. On the strip $m\le k_0<2m$, $0\le k_1<m$, each transverse filter is at least $1/2$ and $\rho^n\ge e^{-12}$. Counting these $m^2$ modes and retaining the sign on all others gives the [uniform estimate](../../Lean/FiniteLevel/ParityOddLine.lean)

```math
B_j\ge b_g=\frac{gs}{4}\frac{e^{-12}}{16\cdot 8^2}>0 .
```

[ParityTransport](../../Lean/FiniteLevel/ParityTransport.lean) realizes this multiplier by pairing a filtered 0 potential with the 1 curl in the finite Maxwell noise space. Vary the first 0 curl by this potential. In the odd part of its square the two cross terms are equal. [Gaussian integration](../../Lean/FiniteLevel/ParityGaussian.lean) gives three equal color contributions. The resulting scaled first variation is

```math
M_{m,j}=6 E_j B_j\le -6\mu b_g.
```

## The remaining signed estimate

This section describes the earlier reduction. [Signed matching](FIELD-MATCHING.md) and [the Gaussian remainder bound](GAUSSIAN-TAIL.md) now complete the argument by a different route.

Define $\eta_g=3\mu b_g>0$. The [one-sided comparison](../../Lean/Observables/ParitySurvival.lean) asks for

```math
W_{m,j}-M_{m,j}\le \eta_g .
```

It suffices to prove this on arbitrarily fine grids for **one** fixed $m$ and $p$. In that case $d^5P_1(d)\le-\eta_g$. Equivalently, the [single integral](../../Lean/Observables/ParityDefect.lean) to bound from above by zero on those grids is

```math
\int \chi_p e^{-\beta W}\left[
d^5\,\mathrm{Re}(Y_{00}(x))\,\mathrm{Re}(Y_{01}(y))\,\mathrm{Im}(\det D_W)
-(M_{m,j}+\eta_g)a^6\,\mathrm{Re}(\det D_W)
\right]dU.
```

An upper bound $C d$ for the discrepancy at arbitrarily large $m$, with $C$ independent of $m$ and arbitrarily fine grids at each such $m$, also suffices. This would prove the signal at arbitrarily short positive separations. The remaining estimate must control the nonlinear interacting contribution, including normalization. The [direct criterion](../../Lean/Observables/ParityRegulatorMatch.lean) uses the unrestricted moment and the true Gaussian Wilson response. The reference variation and cutoff bounds alone cannot establish it.

## A multiscale route through the unrestricted integral

[The first microscopic step](../../Lean/Observables/ParityWilsonLayer.lean) has been checked for the signed law. The quadratic Taylor coefficient of the actual Wilson phase enters as a third cumulant of the conditioned high-field Gaussian. [A two-coordinate measurement](CLUSTER-REMAINDER.md#measuring-the-kernel-with-two-coordinates) recovers the whole quadratic kernel with a uniform error in an exponentially weighted row norm. For the [common source](MATCHING.md#what-cancels-in-the-interacting-calculation), the corresponding imaginary quartic and drift terms vanish. At a fixed physical separation the entire first direct increment tends to zero on the admissible refinements.

[The connected field produced by the first step](PROPAGATION.md#integrating-the-first-connected-field) also has vanishing expectation after integration under the unrestricted coarse law. The two conditional means still carry information about the signed level. At later steps, near the physical separation, the connected field has to be retained.

[The propagation theorem](../../Lean/Observables/ParityLagLimit.lean) follows both marks and the connected field through the complete sequence on small cubes. For any prescribed accuracy and sufficiently short fixed separation, a fixed number of scales and preceding source terms suffices. This argument estimates differences from real reference fields directly. It avoids the extra projection hypothesis in the earlier [conditional estimate](CLUSTER-REMAINDER.md#reducing-the-parity-test-to-a-finite-band). The [fixed-cube comparison](FIELD-MATCHING.md) uses a corrected Gaussian history to address the [comparison on the retained scales](PROPAGATION.md#the-remaining-sign-comparison).

## A stronger comparison for the short-distance coefficient

[Comparison](../../Lean/Observables/ParityResponse.lean#L49) keeps the order of limits explicit. In this section $j$ indexes separations and $a$ denotes the mesh spacing. At each fixed distance $d_j=2Lt_j$ remove the mesh, then let $t_j$ decrease to zero along a sequence. In the proposed calculation $E$ is the scaled transverse Maxwell line and $B$ is the scaled imaginary 01 line divided by $d_j$. The required successive limits are $-1/(4\pi)$ and $g_3^2s/(16\pi)$ respectively. In addition, on arbitrarily fine meshes at every sufficiently large $j$ one needs

```math
\left|d_j^6 P_{1,a} - 6d_j E_{j,a}B_{j,a}\right|\le d_j r_j,
\qquad r_j\longrightarrow0 .
```

The factor six represents two cross pairings and three colors. The line arrays, their successive limits and the error bound are hypotheses of this theorem. To use the criterion one must construct them and bound the error for the full signed gauge integral, including its normalization. A smooth-background calculation alone leaves that step open.

[Under these hypotheses](../../Lean/Observables/ParityResponse.lean#L87-L114), Lean gives

```math
\lim_{j\to\infty}d_j^5P_1(d_j)=-\frac{3g_3^2s}{32\pi^2}<0.
```

This criterion was an earlier route to the coefficient. On small fixed cubes the [full proof](PARITY-PROOF.md) obtains the signed error estimate by controlling the Gaussian remainder and evaluating the two centered lines. With $s=1/\pi$ the [result for the continuum pair](../../Lean/Matching/PhysicalParity.lean) has exactly the value above. The mass gap and infrared topological level remain open.

## Verification

For the current results use the [matching verification record](MATCHING-VERIFICATION.md). The counts below are historical.

The [verification record](../verification.txt) separates the original release from the parity extension. The full audit and batch kernel replay passed on 12,667 modules including the root. All 399 parity additions were independently recompiled and replayed from their own imports. The [named checks](../../Tests/Results.lean) include the first connected field, its integrated expectation, propagation through all scales, the two geometric error estimates and the conditional sign test. The [build guide](../BUILD.md) gives the pinned environment and replay commands.
