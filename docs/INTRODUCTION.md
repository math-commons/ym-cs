# From Wilson Yang–Mills to YM–CS

Suppose we want the two-point function of $\operatorname{tr}(F_{12}F_{20})$ on a rectangular three-torus at Chern–Simons level $k$. Can we give it a cutoff-independent meaning even though the weights of individual gauge fields are complex? For the reference-subtracted field defined below, the answer is **yes at every fixed integer $k$**, for distinct insertion points. The same construction works for any finite product of the six quadratic fields.

For a reader of OpenAI’s four-dimensional Wilson construction, there are three useful points of comparison.

* **Ultraviolet scaling.** In three dimensions $g_3^2$ has units of mass. We fix it and take $\beta=4/(a g_3^2)$ as the lattice spacing $a$ tends to zero. Blocking by a factor $\ell$ takes this inverse coupling to $\beta/\ell$. We can study arbitrarily many fine scales while stopping at a fixed physical resolution.
* **Fermions.** If you come from the massive QCD construction, the important change is the role of the Wilson operator. Here the fermions induce the phase of the gauge integral. Their bare mass stays fixed in lattice units, so its physical magnitude grows like $1/a$. There is no light quark mass to tune. We ask for gauge-invariant observables built from links.
* **Scope of the theorem.** OpenAI’s [pure Yang–Mills construction](https://github.com/yang-mills-group/OpenAI-YM-20261104) treats a broad algebra of renormalized local fields and proceeds to a vacuum sector in infinite volume. Our fixed-torus theorem singles out six fields and gives pointwise convergence off the diagonals. The infinite-volume field theory remains a separate problem here.

## How the level enters

Put periodic SU(2) links on the torus. Write $W(U)=\sum_p(1-\frac12\operatorname{Re}\operatorname{tr} U_p)$, use product Haar probability $dU$, and let $d(U)=\det D_W(U)$ for one two-component fundamental Wilson fermion. The [cutoff prescription](../Lean/Regulator/TorusRegulator.lean#L100) is

$$
Z_k=\int e^{-\beta W(U)}d_k(U)\,dU,\qquad
d_k(U)=
\begin{cases}
d(U)^k & k>0,\\
1 & k=0,\\
\overline{d(U)}^{\,|k|} & k<0.
\end{cases}
$$

Thus $k=0$ gives three-dimensional pure Wilson theory. At $k=1$ we integrate one full determinant, including its modulus. Changing the sign of $k$ conjugates the weight. Throughout, $\langle O\rangle$ means inserting $O$ in this integral and dividing by $Z_k$.

The covariant shifts $S_j$ include an antiperiodic fermion sign across each of the three seams. With Wilson parameter one and bare mass $-1$ in lattice units, the operator is

$$
D_W=2I-\sum_{j=0}^2
\left(\frac{1-\gamma_j}{2}S_j+\frac{1+\gamma_j}{2}S_j^\dagger\right),
\qquad (\gamma_0,\gamma_1,\gamma_2)=(\sigma_2,-\sigma_1,\sigma_3).
$$

**Why call this a Chern–Simons level?** The physics motivation comes from the parity-odd response of this heavy Wilson band. For a fixed smooth Hermitian connection with $U_j=I+iaA_j+O(a^2)$, the smooth-background calculation gives the following leading term in the log of the weight, with trace in the fundamental representation,

$$
\log\frac{d_k(U_A)}{d_k(1)}
=\frac{ik}{4\pi}\int\operatorname{tr}
\left(A\wedge dA+\frac{2i}{3}A\wedge A\wedge A\right)+O_A(a)
$$

for fixed $k$ on the branch near the free links. This explains the sign and the choice of mass. The [short calculation](continuum/LEVEL.md) is a paper argument. The Lean theorem takes the determinant integral itself as the definition. It does not pass this smooth-field expansion through an integral over fluctuating links or identify an infrared topological level.

## Which two-point function?

Write $B_i=\frac12\epsilon_{ijk}F_{jk}$. The lattice representative of $B_i$ uses the four plaquettes normal to $i$ meeting at $x$, each transported back to $x$ with the same orientation. These four leaves give the [clover](../Lean/Regulator/TorusObservables.lean#L46)

$$
X_i(x)=\frac1{8i}\sum_{\text{four leaves }P}(P-P^{-1}),\qquad
Y_{ij}(x)=\frac{\beta}{2}\operatorname{tr}(X_i(x)X_j(x)),\quad i\le j .
$$

On a smooth field $X_i\sim a^2 B_i$, so $a^{-3}Y_{ij}$ has leading term $2\operatorname{tr}(B_iB_j)/g_3^2$. This gives the engineering normalization. The quantum definition also fixes the additive constant by choosing a physical reference cube of side $R$.

For example, on a torus of periods $L$, the mixed two-point function is

$$
G_{01,01}^{L,R}(x,y)=
\lim_{a\to0}\left\langle Q_{01}^{(a,R)}(x_a)\,Q_{01}^{(a,R)}(y_a)\right\rangle_{L,a},
\qquad
Q_{ij}^{(a,R)}(x)=
\frac{Y_{ij}(x)-\langle Y_{ij}(0)\rangle_{R^3,a}}{a^3}.
$$

Both expectations use the same $k$ and spacing. The subtraction uses the nearest lattice realization of the **reference cube** even when the measured torus is much larger. This keeps one convention across volumes and preserves the volume dependence of the one-point functions. For the partition function one likewise subtracts the reference log density times the observed volume from $\log Z_k$. In the [Lean definitions](../Lean/Regulator/TorusLimit.lean#L33), `g₂` denotes $g_3^2$.

[`fixed_torus_limit`](../Lean/Observables/FixedTorusConstruction.lean) and the [uniqueness theorem](../Lean/Observables/FixedTorusFields.lean) say that any lattice sites approaching $x\ne y$ modulo the periods give the same answer. The periods themselves may approach $L$ through arbitrary admissible meshes. The result is continuous and the convergence is uniform on compact separated families. Taking $x=y$ would require additional control of contact terms.

## Where the OpenAI proof enters

The direct import is quite specific. [Three modules of OpenAI’s free gauge kernel](../Lean/Kernels/FaceRows4.lean) supply a four-dimensional locality estimate. We need to know how much the fine field that minimizes the blocking action changes when we vary a coarse link. The quantity that enters a clover is the curl of this response.

To use the four-dimensional estimate, lift the linearized spatial links periodically to a common cube, extend them constantly along an extra coordinate and set the extra link component to zero. Average over the copies on return. The [comparison of quadratic minima](../Lean/Kernels/Compare.lean) identifies the minimizing curl. The [resulting three-dimensional estimate](../Lean/Kernels/Descent4G.lean#L67) has the form

$$
d_{\rm fine}S^0=R_\ell d_{\rm coarse},\qquad
\sup_x\sum_y e^{\mu\,\mathrm{dist}(x,\ell y)/\ell}
|R_\ell(x,y)|\le C\ell^{-2}.
$$

Here $S^0$ is the linearized interpolation and $d$ is lattice curl. A fine face carries the expected area factor $\ell^{-2}$, and distant coarse faces have exponentially little influence. The constants work across blocking depths and rectangular periods. This step uses an auxiliary coordinate in a quadratic problem. The interacting gauge fields and fermions live in three dimensions throughout.

The [nonlinear argument](continuum/FIXED-TORUS.md) then controls the corrections to this interpolation in a common gauge. For the two clovers at $x$ and $y$, positive physical separation leaves room to compare their local representatives on successive grids. The proof obtains summable differences and [compares two coprime refinement factors](continuum/GRIDS.md). The latter step rules out a residual dependence on where the cutoff lies within a geometric sequence of scales.

## Two uses of positivity

**During blocking**, a rare set under a positive gauge measure can matter after division by a small signed partition function. The proof carries [three integrals through the same sequence of cuts](../Lean/Kernels/UniformThree.lean). With $d\mu=e^{-\beta W}dU$, the basic estimate on a discarded event $E$ is

$$
\left|\int_E d_k\,d\mu\right|^2
\le \mu(E)\int_E |d_k|^2\,d\mu .
$$

Both factors are nonnegative. Using the [same history](../Lean/Regulator/RecordedRun.lean#L45) makes their exceptional events line up. This controls the cost of discarding fields. A [separate comparison of the signed normalizations](../Lean/Kernels/UniformSigned.lean) tracks the scalar factors accumulated during blocking. [Restoring the original partition function](../Lean/Kernels/UniformScalar.lean) is essential because our two-point function is a ratio.

**At a time cut**, retain the fermion states. The [Wilson transfer calculation](../Lean/Regulator/LatticeTrace.lean) expresses the determinant using a trace over these states. Temporal gauge integration imposes Gauss’s law. For a reflected pair of half-histories the two amplitudes are adjoints, so gluing gives a squared norm. This is how the [positive finite trace](../Lean/Regulator/CellStrict.lean) and [reflection-positive clover products](../Lean/Continuum/CloverGram.lean) coexist with a complex link density.

## What happens at long distances?

In the unit normalization $g_3^2=R=1$ at $k\ge0$, we can send the time period to infinity on a [fixed spatial torus](continuum/CYLINDER.md). The decay rate can depend on the spatial periods. We can also send all periods to infinity for the [bulk pressure](continuum/BULK-PRESSURE.md), at every integer level. To see what information this loses, imagine $\log Z=pV+\log d+o(1)$. Dividing by $V$ recovers $p$ and erases $d$, the candidate multiplicity of the low-energy band.

A [sufficient estimate for infinite-volume clovers](continuum/INFINITE-CLOVERS.md) requires $\exp(\log Z-pV)$ to approach a positive integer exponentially fast on growing boxes of bounded aspect ratio. It would give a uniform decay bound off the stationary subspace. We would still need a [nonvanishing test](continuum/ELEMENTARY-SIGNAL.md) to show that any excited state survives. This brings us back to our example. With axis 2 as time, a strictly positive real part of the limiting $Q_{01}$ pair at equal spatial positions and time separation 2 would suffice. Both interacting estimates remain open.

A [thin Wilson square](wilson/WILSON.md) poses a different ultraviolet problem. Its physical side stays fixed as the number of links grows. For sufficiently small cubic tori and a restricted range of sides, dividing a pair by the two single-loop expectations gives a subsequential continuum result for continuous spatial tests. The connected part could vanish. The [claims report](../REPORT.md) gives the exact restrictions, the sharp-position error estimate and the remaining work on both tracks.
