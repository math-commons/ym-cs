# Sharp spatial offsets for separated projections

**Status.** The estimate for finite-width observables, the contact sum, the removal of smearing, the geometric split and an abstract limit identification are in [eleven Lean modules](../../Lean/Separation). The application to the actual marked squares below is a paper argument for review. It uses the checked small-square regime of [WILSON.md](WILSON.md) and is independent of the proposed larger-square extension.

## Statement and scope

Use the [joint extraction](../../Lean/Wilson/WilsonSpaceLossPeriod.lean) on the small fixed physical cube. Normalize each coordinate period to one. For fixed side labels $p,q$, let $\alpha_p,\alpha_q$ be their limiting side fractions, both strictly less than $1/2$. Denote by $K_n^{pq}(v,u)$ the [centered uncut ratio](../../Lean/Wilson/WilsonSpaceBlendData.lean) with $p$ shifted by $v$ in the spatial slice at date $u$ and $q$ at zero. Write $L$ for the common fine period, $a=v/L\bmod1$ for the displacement of the two lower corners and $t=u/L$. Put
$$
 G^{pq}(a,t)=\langle\eta_q(t),T(-a)\eta_p(t)\rangle
$$
with the [projected sharp vectors](../../Lean/Wilson/WilsonSpaceSourcePoint.lean), using equal half-circle parameters. Define
$$
 \mathcal D_{pq}=\{a:\ \alpha_q<a_j<1-\alpha_p\quad(j=0,1)\}.
$$
Equivalently the two closed projected intervals have a positive gap on both sides of the circle along **each** spatial axis. In this region the proposed conclusion is
$$
 K_n^{pq}(v,u)-G^{pq}(a,t)\ \longrightarrow\ 0 \tag{1}
$$
uniformly on compact subsets of $\mathcal D_{pq}\times(0,1)$ on the same subsequence. It includes all rounding choices whose limits lie in that open set. The sharp error in [the general disk bound](../../Lean/Wilson/WilsonSpaceCompactSharp.lean) can therefore be removed here without a momentum-tail hypothesis.

A single separated axis still gives stability under small relative shifts along that axis, uniformly in the transverse displacement. For convergence to the continuous part in that case we smear the transverse displacement. The argument does not treat general sharp pairs with overlapping projections, even if the two loops lie at different times. It makes no assertion of a nonzero connected signal.

## 1. A finite reflection estimate

On an even box with period $2(r+1)$ in a chosen axis, use coordinate 2 for that axis after a [cyclic permutation](../../Lean/FiniteLevel/LoopTimeChargeAxes.lean). This proper rotation preserves the full signed expectation. Write $\Theta$ for reflection in the site plane at coordinate zero, and $\tau_s$ for translating an observable by $s$ along the chosen axis. Take a finite family of continuous complex functions $F_i$ depending only on links with base heights in $[R,r-R-1]$, $R\ge0$. Define
$$
 D_{ij}(s)=\left\langle (\tau_s F_i)\,\overline{F_j\circ\Theta}\right\rangle .
$$
Here $\beta_0\ge1$, the level is nonnegative integral, and the brackets denote the actual normalized torus expectation.

The [translation identity](../../Lean/Separation/WindowTranslate.lean) converts this to the link-reflected form with shift $s-1$. For $|x_a|\le R$, any choice of labels $i_a$ and $d=0,1$, the matrices
$$
 [D_{i_a i_b}(x_a+x_b+d)]_{a,b}
$$
are positive semidefinite. [Both reflection forms](../../Lean/Separation/WindowHankel.lean) apply because [the slab check](../../Lean/Separation/WindowSlab.lean) puts the translated observables inside the common patch. The proof uses the link reflection $z\mapsto -z-1$ and site reflection $z\mapsto-z$. Keeping both prevents a parity gap. Taking the two shifts $\lfloor s/2\rfloor$ and $\lfloor s/2\rfloor+h$ with opposite coefficients gives [matrix convexity](../../Lean/Separation/WindowConvex.lean) for $s,s+2h\in[-R,R]$.

If $D_{ii}(s)\le B$ for every label and $|s|\le R$, then for any integer $m\ge1$ with $m|h|\le R$,
$$
 m |D_{ij}(h)-D_{ij}(0)|\le 2B. \tag{2}
$$
Indeed $A=m(D(h)-D(0))$ satisfies $D(mh)-A\ge0$ and $D(-mh)+A\ge0$ in matrix order by convexity and $D(0)\ge0$. For each of the two positive matrices twice the absolute mixed entry is bounded by the sum of the two diagonal entries. Summing cancels the diagonal entries of $A$. Bounding the mixed entries of $D(\pm mh)$ by $B$ proves [the estimate](../../Lean/Separation/WindowMotion.lean).

## 2. Placing the two squares

Fix one separated axis, with integer side lengths $a,b$ of $p,q$ respectively, and $v_j$ represented in $[0,L)$. The empty distances are $d=v_j-b$ and $L-a-b-d$. On a compact subset of the separation region, both are at least a fixed positive fraction of $L$ eventually. The distances of $a,b$ from $L/2$ also grow linearly. Choose $R=\lfloor cL\rfloor$ with fixed $c>0$ small enough that
$$
 a+2R+2,\ b+2R+2\le L/2,\qquad d\ge2R,\qquad L-a-b-d\ge2R+4 .
$$
By [split_gap](../../Lean/Separation/WindowSplit.lean) there are $x+y=d$ with $[x,x+a],[y,y+b]\subset[R,r-R-1]$.

Place $p$ on $[x,x+a]$ and the positive-side representative of $q$ on $[y,y+b]$, retaining all other coordinates. A site reflection takes the latter to $[-y-b,-y]$. Each directed edge pulls back to the reflected edge, with inversion on a reflected axis link. Thus the boundary word of the square changes by cyclic re-basing and reversal. The fundamental trace is real and invariant under both. See [the link formulas](../../Lean/FiniteLevel/LoopTimeMixedSite.lean) and [the square convention](../../Lean/FiniteLevel/LoopMarkedCoverBoxRun.lean). All link origins of either positive-side square lie in its indicated interval, including the two transverse sides. The normalizing single expectations are [real](../../Lean/Wilson/WilsonRidgeRP.lean), translation invariant and [nonzero](../../Lean/Wilson/WilsonLattice.lean). The positive-side functions are the two traces divided by their respective means.

After reflection and translation back, the displacement of the lower corners is $x+y+b=v_j$. In (2) the entry at $s=h$ increases that component by $h$. Other coordinates, including the physical time lag, are unchanged. The same description for a diagonal entry gives a pair of equal-size squares at a possibly different spatial displacement.

## 3. A time average with a mesh-independent cost

For a small fixed $\delta\in(0,1/4)$ take $b_0=\lfloor\delta L\rfloor\ge1$. Before applying (2) replace each positive-side function by its average over $b_0$ successive original time translates, starting at the prescribed date. The strip support is unchanged. At a diagonal entry, two dates $i,j$ in these sums give time distance $|i-j|$. For each spatial offset the modulus of the uncentered normalized pair is bounded by
$$
 f(s)=20 e^\theta (L/(s+1))^\theta,\qquad s=|i-j|,\quad 0<\theta<1 .
$$
For the two signs of the lag use common time translation and interchange of the identical insertions. For the arbitrary spatial displacement use [mixed_abs](../../Lean/Wilson/WilsonMixedData.lean) at that lag with the two [in-place bounds](../../Lean/Wilson/WilsonLattice.lean), including lag zero. Equivalently the centered spatial kernel is [positive definite](../../Lean/Wilson/WilsonSpacePlaceBlock.lean) and adding $1$ preserves positivity. All estimates use the same uncut normalization.

By [counting the lags](../../Lean/Separation/WindowContact.lean) and [expanding the integrated products](../../Lean/Separation/WindowSum.lean), the averaged diagonal entry is bounded by
$$
 B_\delta=\frac2{b_0}\sum_{s<b_0} f(s)
 \le \frac{40e^\theta}{1-\theta}(L/b_0)^\theta
 \le \frac{40e^\theta}{1-\theta}(2/\delta)^\theta .
$$
The first inequality on the sum uses $\sum_{s=1}^b s^{-\theta}\le\int_0^b x^{-\theta}dx$. The bound is uniform in the mesh for fixed $\delta$. In Lean the sums are unnormalized and both sides carry $b_0^2$, which cancels.

For each $\varepsilon>0$ choose $\delta$ so small that every mixed entry used at shifts $0,h$ differs from the corresponding sharp-date value by at most $\varepsilon$, on all sufficiently fine meshes with the original lag in a fixed compact interior interval. This follows from [the mixed time modulus](../../Lean/Wilson/WilsonMixedSlab.lean) for arbitrary moving positions. More explicitly, failure would give a sequence with date spreads shrinking to zero, spatial sites allowed to vary, and lag fractions converging after extraction to the same interior point. Apply that lemma on the subsequence with the same limiting date for both roundings and an arbitrarily large fixed integer in its estimate. This contradicts the positive error. No claim about convergence as the lag tends to a contact is used here.

The [sharp-date bound](../../Lean/Separation/WindowUnsmooth.lean) is now
$$
 |K_n^{pq}(v+h e_j,u)-K_n^{pq}(v,u)|
       \le 2\varepsilon+2 B_\delta/m . \tag{3}
$$
Centering cancels in this difference. For $h=o(L)$ any fixed $m$ is eventually allowed. Take $\varepsilon$ small, then fix $\delta$, then $m$ large, then refine. This is [sharp_motion](../../Lean/Separation/WindowLimit.lean). It proves stability in the separated direction, even at moving transverse offsets. With two separated directions telescope the two shifts. The intermediate displacement stays in a slightly larger compact subset of the same open region.

## 4. Identifying the sharp limit

Work along any sequence with $v/L\to a\in\mathcal D_{pq}$ and $u/L\to t\in(0,1)$. The spatial kernels converge weakly against every continuous test to $G^{pq}(\cdot,t)$. For a fixed character this follows by taking the same character weight on both loops in [the all-tests theorem](../../Lean/Wilson/WilsonSpaceTorusPeriod.lean). The finite [mode identity](../../Lean/Wilson/WilsonSpaceBlendSignals.lean) gives its coefficient. The [projected vector integral](../../Lean/Wilson/WilsonSpaceSourcePoint.lean) and Haar invariance give the coefficient of $G^{pq}$. Uniform approximation by trigonometric polynomials and the interior bound give the general case. This uses only weak convergence, with no tail control.

Subtract the sampled continuous kernel at $t$. For every fixed integer $k\ge1$ take a nonnegative continuous bump supported inside distance $1/k$ of $a$ with positive integral, normalized on the sample grid to sum to one. Its average of the difference tends to zero by weak convergence and Riemann sums. If the difference at the selected sharp points stayed bounded away from zero, take increasingly fine violating meshes where the $k$th average is arbitrarily small. By the triangle inequality some point in its support would have a value differing by a fixed positive amount from the selected sharp value, contradicting (3) and continuity. [WindowIdentify](../../Lean/Separation/WindowIdentify.lean) checks this argument for complex numbers and arbitrary varying finite sets. Compactness gives uniformity in (1).

With just one separated coordinate the same argument works after summing over the other coordinate against a fixed continuous test with normalized counting measure. Estimate (3) survives that sum at cost at most the sup norm of the test. Weak convergence now uses product tests.

For a compact set of spatial offsets in $\mathcal D_{pq}$, (1) also gives convergence for the piecewise constant time profiles in $L^p(0,1)$ for $1\le p<1/\theta$. Indeed near the two endpoints the centered profiles have the uniform integrable majorant in power $p$ obtained from $1+20 e^\theta\min(t,1-t)^{-\theta}$ and the two lag orientations. The continuum bound follows by pointwise passage on the interior. This deduction uses the fixed $\theta$ of the setup.

## 5. A quantitative variant

This paper estimate strengthens the continuity used in §3. It reuses (2) in the **original time direction**, before applying it to a spatial gap. Fix $\lambda>0$ and interior lags $\lambda L\le u\le (1-\lambda)L$. Choose $R_t=\lfloor\lambda L/8\rfloor$. Both time supports have width zero, so [the same split](../../Lean/Separation/WindowSplit.lean) with $a=b=0$ and $d=u$ places the two positive representatives at dates $x,y\in[R_t,r-R_t-1]$. Their spatial locations are arbitrary. The site reflection reverses the date alone. At argument $s$, the diagonal time lags are $2x+s$ and $2y+s$, hence lie in $[R_t,L-R_t]$ for $|s|\le R_t$. By the two orientations of the raw bound, their cost is at most
$$
 B_t=20e^\theta(L/(R_t+1))^\theta\le20e^\theta(8/\lambda)^\theta.
$$
For $1\le |d'|\le R_t$, take $m=\lfloor R_t/|d'|\rfloor\ge R_t/(2|d'|)$ in [slab_motion](../../Lean/Separation/WindowSlab.lean). We obtain, uniformly in the displacement,
$$
 |K_n^{pq}(v,u+d')-K_n^{pq}(v,u)|\le 4 B_t |d'|/R_t .
$$
The case $d'=0$ is immediate. Thus the time error in (3) can be taken to be $C_{\lambda,\theta}\delta$ when $b_0-1\le R_t$.

In a separated spatial direction with strip margin $R\ge c_0 L$ for fixed $c_0>0$, put $\rho=|h|/L$. For $1\le |h|\le R$ the same floor choice in (3) gives a bound
$$
 C_{\lambda,\theta,c_0}\big(\delta+\rho\delta^{-\theta}\big).
$$
For sufficiently small $\rho>0$ use $\delta=\rho^{1/(1+\theta)}$. This obeys the time restriction and $\delta L\ge1$, so $\lfloor\delta L\rfloor\ge\delta L/2$ even at a one-link spatial displacement. For larger $\rho$ use the uniform interior bound, increasing the constant. This gives the spatial modulus
$$
 |K_n^{pq}(v+he_j,u)-K_n^{pq}(v,u)|
 \le C'_{\lambda,\theta,c_0}(|h|/L)^{1/(1+\theta)}
$$
for fine meshes. The exponent is for the $\theta$ fixed in the small-torus setup. Sending $\theta$ to zero while holding the physical period fixed is not justified. The estimate is local to separated projections and gives no global high-frequency bound.

## Convention checks

[The finite check](../../Tests/Finite/geometry.py) explicitly compares directed link words under site and link reflection, including wrapped transverse edges, reversal and the basepoint shift. It also checks the offset formula at every shift in the allowed strip for a finite sample of widths, including the zero-width time case. [Results](../verification.txt) cover 5,192 words and 53,517 placements. These tests concern conventions and do not evaluate any signed integral.

## Review priorities

Check the use of the two reflection parities in the rotated coordinates, the real normalization under reflection, the matching of offsets to **lower corners**, and the use of the time bound on the reflected diagonal with arbitrary spatial translation. The remaining formal work is to instantiate [Witness](../../Lean/Separation/WindowLimit.lean) with these normalized square functions and pass the available all-tests limit to [identify](../../Lean/Separation/WindowIdentify.lean). The paper conclusion does not settle momentum tightness. A high-frequency component supported only where projections overlap is consistent with this argument.
