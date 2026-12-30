# A one-cube excitation criterion

[Final statement](../../Lean/FiniteLevel/LocalActivity.lean) · [Common sample](../../Lean/FiniteLevel/LocalStencil.lean) · [Cutoff readings](../../Lean/FiniteLevel/LocalMeasures.lean) · [Phase and growth](../../Lean/FiniteLevel/LocalGrowth.lean)

**What changed.** All excitation measurements in this criterion are on **one fixed physical cube**. The tradeoff for a pair is a 16-insertion reading. One needs a relative upper bound on it approaching the value predicted by eight independent copies. There is no required coefficient, power of the separation, or phase. This input and the separate thermal bound remain open at interacting levels.

The separated group argument reduces the sixteen-point comparison to estimates on the two members of a single pair. The finite axial bound makes a strictly positive lower estimate sufficient and [AxisGate](../../Lean/FiniteLevel/AxisGate.lean) gives the conditional gap result. The analytic inputs for the interacting histories are still required.

There is also a two-cube argument for mixed pairs. It trades the sixteen-point asymptotic for an eight-point upper bound and a four-point asymptotic. Its geometric application is a paper proof.

## The finite test

Fix $k\ge0$, a cube of side $c>0$ and word length $m$, for example $m=2$. For each positive integer $n$ choose a word $P$ of $m$ labeled clovers at distinct points of $(0,c/2)^3$. Reflect it independently across the three coordinate planes to make eight copies. Use **one** even lattice of observations for the $8m$ points and restrict it to the original octant to read $P$. The spacing tends to zero, the physical lengths tend to $c$, and all sample coordinates tend to the selected separated points. Keep $P$ fixed through this refinement.

Both readings use the same signed determinant, reference centering and a cutoff of order $8m$. With unit coupling and unit reference length the plaquette radius is $(200+64m)\log(\beta)/\beta$. Take the norm of the normalized complex expectation after integration. Write $G_j$ for the single word and $O_j$ for the complete eight-copy word. Require on arbitrarily fine observations

```math
                 G_j>n,\qquad
                 O_j < \big[(1+1/(n+1))\,G_j\big]^8 .                    \tag{1}
```

Lean indexes $n$ from zero. The tests at larger $n$ imply the earlier ones at the same observations. The eight-copy reading is a **single product expectation**. Reflection signs of fixed tensor labels have modulus one. [LocalStencil](../../Lean/FiniteLevel/LocalStencil.lean) verifies separation, the number of labels, and joint convergence of the restricted observations. [LocalMeasures](../../Lean/FiniteLevel/LocalMeasures.lean) proves the two limits on those same grids.

For a pair take, for instance, the mixed $01$ clover at $(c/4,c/4,c/4\pm d/2)$ with $0<d<c/2$. Its replicas consist of eight pairs with macroscopically separated centers as $d\downarrow0$. Condition (1) would follow from an unbounded continuum pair along a sequence on this cube and a limsup of the ratio $O/G^8$ at most one along that sequence. The gap theorem allows any other fitting words of this length. The thermal test can still use the order-eight cutoff on its own geometries. The two cutoffs pass separately to the same continuum prescription.

## Proof of the implication

At fixed $P$ write $G,O$ for the two continuum magnitudes. [LocalSlack](../../Lean/FiniteLevel/LocalSlack.lean) and [LocalActivity](../../Lean/FiniteLevel/LocalActivity.lean) establish equivalence of (1) for all $n$ to the following condition for all $n$,

```math
      \exists\,P,H:\quad n<H,\qquad
        (1-1/(n+1))H<G<H,\qquad O<H^8 .                                 \tag{2}
```

Indeed apply (1) at $n+1$. Its limiting weak inequalities allow $H=(1+1/(n+1))G$, leaving both required strict margins. In reverse apply (2) at $n+1$ and use $(1+1/(n+1))(1-1/(n+2))=1$. The two strict inequalities persist under sufficiently fine refinement. No uniform convergence in $n$ or prescribed cutoff error is required.

Choose such words $P_n,H_n$ and divide each **complex** single reading by $H_n$. Their moduli approach one and their values lie in the closed unit disk. [LocalPhase](../../Lean/FiniteLevel/LocalPhase.lean) extracts a subsequence converging to some $z$ with $|z|=1$. The strict upper bound on the eight copies supplies the fixed-cube hypothesis of the continuum fusion argument. Its [complex transfer theorem](../../Lean/Observables/FusionFreePlane.lean) puts the same limit on the normalized plane readings under finite thermal rank. As $H_n\to\infty$ the unnormalized plane magnitudes diverge on that subsequence. If the reconstructed state were purely stationary then all fixed-length readings with distinct points would be bounded by a finite sum over label lists on a single fixed placement. [LocalGrowth](../../Lean/FiniteLevel/LocalGrowth.lean) derives the contradiction.

**Conclusion.** At a common positive integer $k$, use either the wall comparison or the conditional block test for rank at most $r\ge1$. Under (1), the clover plane exists and has a finite strictly positive sharp mass gap above the stationary space. [at_one_level](../../Lean/FiniteLevel/LocalActivity.lean) specializes to $m=2$ and rank ceiling $2k$. The signal is sufficient. No necessity assertion for an unbounded short-distance pair follows from nonstationarity.
