# Comparing the two clovers using ordinary plaquettes

[Fixed-torus implication](../../Lean/Observables/PatchTests.lean) · [Local comparison](../../Lean/Observables/PatchPair.lean)

The two-resolution clover cancellation follows from three bounds on a single representative of the stationary lift. This comparison uses the compact $SU(2)$ predictor with its actual paths and normalization. It applies to all six components of the observable, including the mixed pairs. The argument is deterministic. The separate noise estimate puts back the independent link noise.

## Three bounds that suffice

Use a setup $p$ as in LIFTS, one stationary arc of length $d$, dilation $b=l^d$ and terminal inverse coupling $H=\beta/b$. Choose one representative in the fine angle chart of the lifted field over the terminal real chart. Write $A_i^\alpha(x)$ for the normalized angle coordinates of a link, $P_{ij}(x)$ for the **full group plaquette** in that representative and $\Delta_u$ for an ordinary forward difference with step one. In the anchored absolute Taylor norm at $x$ it suffices to prove

```math
  \|A_i^\alpha(x)\|\le C b^{-1},\qquad
  \|(dA^\alpha)_{ij}(x)\|\le C b^{-2},\qquad
  \|\Delta_u P_{ij}(x)\|\le C b^{-5/2}.
```

The curl $dA$ is the signed sum of the four angle rows. The last bound is entrywise on the complex $2\times2$ matrix. All the series have the same terminal variables. The distance from the fine anchor to their terminal corners is measured in terminal lattice units. These bounds include the constant term. A choice of unrelated gauges at neighboring sites would not justify the third estimate.

[InFrame and SmoothRows](../../Lean/Observables/PatchRows.lean) specify this test. The constants $`C,a_*>0`$ may depend on the setup. The estimates must hold uniformly for $`H\ge a_*`$, all sufficiently large $d$, all terminal shapes and all the allowed arcs. [`row_construction`](../../Lean/Observables/PatchTests.lean) gives the full fixed-torus limit from this test for two sufficiently large coprime odd factors. The [one-step induction](LOCAL-ROWS.md) supplies these bounds for the chosen setups. EXTENSIONS gives a more local sufficient criterion.

## The local result

Put $t=b^{-1/2}$. Write $O(t^n)$ for an absolute Taylor cost at most $C t^n$, eventually in the depth. In [PatchRate](../../Lean/Observables/PatchRate.lean) this is `Holds`. It requires a single series valid on the whole real chart. The grid, anchor, action, field and coupling can vary together. [PatchBlock](../../Lean/Observables/PatchBlock.lean) and [PatchSpin](../../Lean/Observables/PatchSpin.lean) implement the entrywise version for matrix products and inverses. A bounded displacement in fine lattice units costs only a bounded factor in this norm.

Suppose in a bounded neighborhood of a marked fine site $x$ that links differ from identity by $O(t^2)$, plaquettes at $x$ differ from identity by $O(t^4)$ and every nearby plaquette agrees with its counterpart at $x$ up to $O(t^5)$. Here “nearby” allows any family of sites at uniformly bounded fine lattice distance, with the constant allowed to depend on that distance. Let $x'$ be the parent and $Y_h$ the dimensionless clover pair with label $h$. Then

$$
  l^4Y_h(U,x)-Y_h(\mathrm{predict}(U),x')=O(t^9).
$$

[`SmoothPatch.compare`](../../Lean/Observables/PatchPair.lean) and [`SmoothPatch.coarse_small`](../../Lean/Observables/PatchUnit.lean) give this statement. In particular the individual terms are of order $t^8$, and their difference saves a factor of $t$. The proof does not divide by any clover value.

### Why the predictor has the right coefficient

1. A swap of two consecutive steps in a path produces an elementary face. Moving a face of size $O(t^4)$ through a short path near identity costs $O(t^6)$ by the commutator identity. Moving its base costs $O(t^5)$. [PatchSquare](../../Lean/Observables/PatchSquare.lean) handles both signs of each direction. [PatchPaths](../../Lean/Observables/PatchPaths.lean) and [PatchCross](../../Lean/Observables/PatchCross.lean) count the swaps, so crossing two straight runs of length $l$ contributes the $l^2$ power of the elementary face to this accuracy.
2. The paths entering the predictor differ from the straight run by detours of order $t^4$. For a given detour its leading factor is the same at translated bases. [PatchPredict](../../Lean/Observables/PatchPredict.lean) identifies these paths with the ones in the regulator. The normalized average needs a little care. [PatchRoot](../../Lean/Observables/PatchRoot.lean) constructs the analytic square root when the determinant error costs at most $1/8$. [PatchUnit](../../Lean/Observables/PatchUnit.lean) controls normalization on the real chart and excludes the fallback for large depths.
3. For $V\in SU(2)$ the trace of $V-I$ is quadratic in $V-I$ by the determinant identity. Apply this to each path relative to the normalized average. [PatchNormalize](../../Lean/Observables/PatchNormalize.lean) and [PatchBlend](../../Lean/Observables/PatchBlend.lean) show that normalization changes the average by order $t^8$ when the spread is order $t^4$. The predicted link therefore has the same leading detour factor at each translated base in a given direction.
4. The opposite sides of a predicted plaquette cancel these common factors. [PatchFace](../../Lean/Observables/PatchFace.lean) gives the same area coefficient as for a straight square. [PatchLeaf](../../Lean/Observables/PatchLeaf.lean) treats all four transported leaves of a clover. [PatchClover](../../Lean/Observables/PatchClover.lean) takes the antisymmetric part and sums the leaves. The coarse clover matrix equals $l^2$ times the fine one up to $O(t^5)$, while each matrix costs $O(t^4)$. Taking the trace of the pair gives the claimed ninth power.

### Applying the local result on a torus

[PatchExp](../../Lean/Observables/PatchExp.lean) through [PatchAngles](../../Lean/Observables/PatchAngles.lean) control the exponential remainder. The plaquette has linear part given by the curl, and all terms of degree at least two already have size $O(t^4)$ by the link bound. [PatchWalk](../../Lean/Observables/PatchWalk.lean) and [PatchMove](../../Lean/Observables/PatchMove.lean) sum the adjacent differences along short periodic paths and move the series anchors. [PatchInstall](../../Lean/Observables/PatchInstall.lean) installs these bounds in one common representative.

[PatchTrial](../../Lean/Observables/PatchTrial.lean) checks gauge invariance of the comparison. The sites snapped from one fractional position are a fine site and its parent even across the periodic cut. Write $\beta=lF$. Multiplication by the physical factor $4(F/4)^4$ now costs at most a constant times

```math
   F^4 b^{-9/2}=(H/l)^4 b^{-1/2}\le H^4 2^{-d}
   \qquad(l\ge4).
```

This is exactly the gain used by [PatchGain](../../Lean/Observables/PatchGain.lean) and the [signed product argument](PACKETS.md). No convergence of a one-point mean and no identification with a single Wilson current are used.

### Subsequent reduction

The [one-step criterion](LOCAL-ROWS.md) gives a direct induction for the three powers needed by the comparison. The first-difference estimate and uniform analytic disk hold for each recorded Wilson history. The [uniform face estimate](../../Lean/Observables/CellFaceBound.lean), [link interpolation](../../Lean/Observables/FluxLimit.lean) and [analytic realization](../../Lean/Observables/AngleLimit.lean) yield the [fixed-torus theorem](FIXED-TORUS.md).
