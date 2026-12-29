# Shifted Wilson traces at a fixed cutoff

[Main implication](../../Lean/FiniteLevel/WilsonBoxes.lean) · [Exact identities](../../Lean/FiniteLevel/WilsonIdentities.lean) · [Source inventory](../../proofs.sha256)

For every schedule $B$, level $k$ represented by a natural number, mesh $j$ and integer rank parameter $r$, **Schedule.wilson_identities** proves the cut identities used in the five-box argument. There is no smallness hypothesis. The thermal conclusion in **Schedule.Boxes.plane** still needs the numerical fit on arbitrarily fine common meshes, with $r>0$. The sharp positive gap also needs activity.

## 1. The three readings

Use $L=B.\mathrm{count}(j)\ge2$ sites per length unit. Let $W(t,x,y;m)$ be the full complex polynomial Wilson integral at fixed polynomial degree. In the translated direction, spectator and time coordinates the periods are

$$
 (xL,0,0),\qquad (0,yL,0),\qquad (mL,0,tL).
$$

The last forward time link ends at the first layer translated by $-mL$. A positive integer shift and its inverse must be distinguished in the rational formula. At zero displacement the real part is exactly the existing signed polynomial sum on the rectangular torus. The [residue construction](../../Lean/FiniteLevel/PhysicalShift.lean) and [third reading](../../Lean/FiniteLevel/ObliqueSlice.lean) give

* one complex Fourier expansion in the displacement, with each sector coefficient a positive sum of time powers,
* a positive sum of spectator powers for the real part at any fixed displacement,
* the same ordinary sum at zero displacement as the one used in the regulator limit.

All three statements use the same polynomial degree, coupling and determinant power. The calculation keeps the unpaired determinant, including its phase.

## 2. Spin and gauge conventions

A flat central sheet whose sign along each direction stays constant under steps in the other directions can be absorbed by multiplying each link by its assigned central sign. [CentralSheets](../../Lean/FiniteLevel/CentralSheets.lean) proves plaquette cancellation. [FlatSeams](../../Lean/FiniteLevel/FlatSeams.lean) applies Haar invariance to the signed integral. Consequently one may use periodic spatial signs and a single temporal minus sign in each transfer calculation. The original all-negative rectangular convention gives the same integral. This step permits an ordinary order-$x$ site permutation even though an antiperiodic lift on unprojected fermions can have order $2x$.

Each site occurs in two colors, so the lifted [row permutation](../../Lean/FiniteLevel/ColourShift.lean) has determinant one. The [spin transformation](../../Lean/FiniteLevel/SingularLayer.lean) intertwines the full Wilson layer, including singular pivots. At invertible pivots each exterior power carries the determinant factor. Adding the same positive scalar to the two pivots, then taking the limit in the polynomial minors, proves the singular case.

[LastTransporter](../../Lean/FiniteLevel/LastTransporter.lean) multiplies the last temporal transporter on the right by the adjoint permutation. This agrees with the insertion on the left of the ordered Fock product. [WindingDirac](../../Lean/FiniteLevel/WindingDirac.lean) and [WindingFaces](../../Lean/FiniteLevel/WindingFaces.lean) identify the matrix and gauge factors pointwise. [WindingValue](../../Lean/FiniteLevel/WindingValue.lean) groups all Haar variables and removes the flat seam at the level of the integral.

## 3. Why an arbitrary factorization of the positive kernel works

Let $Q(y)^* Q(x)$ be the integrated bond kernel at the chosen degree and $M(x)$ the positive slice. Write $g_m$ for pullback of spatial fields by the site permutation and $R_m$ for its amplified spin action. The one-step matrices are

$$
 H_m=\int Q(x) M(x) R_m Q(g_{-m}x)^*\,d\mu(x).
$$

Only the Gram kernel must be covariant. The auxiliary index of $Q$ need not carry a given representation. [SeamMeans](../../Lean/FiniteLevel/SeamMeans.lean) uses covariance and the change of variables in the spatial Haar integral to prove

$$
 H_m^*=H_{-m},\qquad H_m H_n=H_{m+n}H_0,\qquad H_0\ge0.
$$

[Sewing](../../Lean/FiniteLevel/SeamSewing.lean) and [closing](../../Lean/FiniteLevel/SeamClosure.lean) give $W(t,x,y;m)=\operatorname{Tr}(H_m H_0^{tL-1})$. The [finite model](../../Lean/FiniteLevel/SpatialModel.lean) is defined for spatial steps that are permutations, so it also handles the oblique plane with ordinary closure in the spectator direction.

Write $\chi(a)=\exp(2\pi i a/x)$ and $D_s=x^{-1}\sum_m \chi(-sm)H_m$ over a full set of residues. [SeamBlocks](../../Lean/FiniteLevel/SeamBlocks.lean) and [SeamHeat](../../Lean/FiniteLevel/SeamHeat.lean) prove $D_s^*=D_s$, $D_s^2=D_sH_0$ and, for $L\ge2$,

$$
 D_s^L=D_sH_0^{L-2}D_s^*\ge0.
$$

[Inversion](../../Lean/FiniteLevel/SeamInverse.lean) and the [spectral step](../../Lean/FiniteLevel/SeamSpectrum.lean) give $W(t,x,y;m)=\sum_s\chi(sm)\operatorname{Tr}((D_s^L)^t)$ for every integer $m$ and positive integer $t$. In particular, one family of nonnegative weights works for all odd numerators in a rational projection.

## 4. The period calculation

In time and translated coordinates, let the periods be $(T,uU)$ and $(0,dU)$. Exchange the coordinates and take periods $(U,hT)$ and $(0,dT)$ whenever $uh\equiv1\pmod d$. For $1-uh=ds$, the first description with coefficients $(a,b)$ has exchanged coordinates

$$
 (U(ua+db),Ta)
  =(ua+db)(U,hT)+(sa-hb)(0,dT).
$$

The converse follows by interchanging $u,h$. [PeriodReduction](../../Lean/FiniteLevel/PeriodReduction.lean) computes the quotient by reducing time and correcting space by the winding number. [PeriodFibers](../../Lean/FiniteLevel/PeriodFibers.lean) proves that equality of the period lattices yields an actual site bijection. [DualWinding](../../Lean/FiniteLevel/DualWinding.lean) reverses the spectator at the same time to preserve orientation. [OrientedFaces](../../Lean/FiniteLevel/OrientedFaces.lean), [OrientedValue](../../Lean/FiniteLevel/OrientedValue.lean) and [PhysicalAxes](../../Lean/FiniteLevel/PhysicalAxes.lean) prove invariance of the product of plaquettes and equality of the complex Dirac determinants under this change of frame. The spectator reading uses a cyclic change of frame.

[InverseResidue](../../Lean/FiniteLevel/InverseResidue.lean) specializes this single calculation to both required relations

$$
 W(t,2x,y;x)=W(x,2t,y;t),\qquad
 W(1,cd,y;cu)=W(c,d,y;h).
$$

## 5. Returning to the original Wilson list

[PolynomialWitness](../../Lean/FiniteLevel/PolynomialWitness.lean) identifies the ordinary limit, including the prescribed common bulk subtraction. [WaveSelection](../../Lean/FiniteLevel/WaveSelection.lean) selects one subsequence for all integer boxes and all sector coefficients at the fixed cutoff. Boundedness follows from the converging ordinary totals. The [finite-seam criterion](../../Lean/FiniteLevel/FiniteSeams.lean) passes the identities to that subsequence.

Integer power sums from power two onward identify the ordered nonnegative list by [IntegerPowers](../../Lean/FiniteLevel/IntegerPowers.lean). After tagging the sorted approximants by sector, each limiting tag has first mass at most its prescribed limit. Summing all these inequalities gives equality because the ordinary trace is already known, so [ColorLimits](../../Lean/FiniteLevel/ColorLimits.lean) proves equality in every sector. This handles multiplicities and prevents a loss at the first power. [SeamCriterion](../../Lean/FiniteLevel/SeamCriterion.lean) constructs one set of odd indices simultaneously for the half-shift and rational tests.

The [combined theorem](../../Lean/FiniteLevel/WilsonBoxes.lean) therefore requires only ordinary estimates to propagate the thermal bound. It does not prove those estimates. It also leaves the local nonstationarity test separate.
