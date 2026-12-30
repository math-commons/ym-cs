# A finite-size test using only the central cube as reference

[Precise rate](../../Lean/FiniteLevel/LevelShellsCompare.lean) · [Finite-level implication](../../Lean/FiniteLevel/LevelShellsCriterion.lean) · [General summable version](../../Lean/FiniteLevel/LevelShellsEnd.lean) · [Sizes of the individual integrals](HIGH-MODULUS.md)

The large-level criterion now isolates **which part of a vacuum transfer must be compared across shapes**. Its two field-dependent terms are the actual high integral and the Hessian determinant. The result is a sufficient condition. The finite-size comparison below has yet to be proved.

## The remaining comparison

Use the five or eight [target shapes](CENTER-PRICE.md) and label the central $2\times2\times2$ shape by $B$. Write $v_R$ for the product of the three shape labels, so $v_B=8$. Fix one of the thermal grids and let $H$ be its terminal count. A transfer at chronological step $i<n$ has **output** index $j=n-1-i$ and $V_{R,j}=v_R(H\ell^j)^3$ output sites.

Use the same recorded histories, chosen kernels and real and phase charts as in [the chart criterion](LATER-ANGULAR.md). At the identity field use the selected positive Hessian $A_{R,i}$ on the high variables, and define

```math
 F_{R,i}=\log\left|\int \mathrm{varying}_{R,i}(X)\,d\mu_r(X)\right|
             -\tfrac12\log\det A_{R,i}.
```

Here $\mu_r$ is the independent product of the conditioned Gaussian triples and the integrand includes the incoming signed density ratio. [The exact integral](../../Lean/FiniteLevel/LevelExtractIntegral.lean) uses the identified trimmed window. The identity field is fixed by the selected center. [Nonvanishing at every recorded vacuum](../../Lean/FiniteLevel/LevelExtractLive.lean) follows from the microscopic determinant and the real correction charts, including the terminal chart. [The value of the remainder](../../Lean/FiniteLevel/LevelExtractCell.lean) therefore holds for any aligned choice of kernel.

A sufficient one-sided test on each output scale is

```math
 F_{R,i} - \frac{v_R}{8}F_{B,i}
       \ \le\ \Lambda V_{R,j}\ell^{-4j}.
 \tag{1}
```

The constant $\Lambda\ge0$ is fixed before the level and the refinement depth. The theorem allows $\Lambda$ to depend on the already chosen thermal parameters. No separate pressure or determinant estimate is required in (1). The two terms of $F$ may cancel. The last step $j=0$ allows an order-one excess per output site.

The [summable version](../../Lean/FiniteLevel/LevelShellsTest.lean) also allows

```math
 F_{R,i}-F_{B,i}-m_i(v_R-8)\le H^3 f(j)
```

for any fixed nonnegative summable profile $f$, with $m_i$ common across shapes on that mesh. In (1), take $m_i=F_{B,i}/8$ and $f(j)=216\Lambda\ell^{-j}$. Indeed $v_R\le216$. [The volume calculation](../../Lean/FiniteLevel/LevelShellsFourth.lean) and [summation](../../Lean/FiniteLevel/LevelShellsSum.lean) bound the whole cost by $H^3\sum_j f(j)$ for every depth. Since $H=O(\log k)$, at sufficiently large selected levels this is at most $E(\log k)^4/4$ for any fixed $E>0$.

## An equivalent test on positive numbers

For a measurement let $x_R$ be the modulus of the conditioned high integral, $d_R=\det A_{R,i}$ and $D=\Lambda V_{R,j}\ell^{-4j}$. [The product test](../../Lean/FiniteLevel/LevelShellsMeasure.lean) proves that (1) is equivalent to

```math
 x_R^{16} d_B^{v_R} \le e^{16D} x_B^{2v_R} d_R^8 .
```

It uses integer powers and multiplication. For certified intervals use upper endpoints for the two factors on the left and lower endpoints on the right to verify sufficiency. Interval overlap leaves the comparison undecided. The nonzero and positivity facts are proved for the actual records under the chart assumptions.

## What cancels exactly

At vacuum the normalized kernel has zero mismatch. The number of free triples is $(2\ell^3+1)V_{R,j}$. Write $t=(\beta_i/\ell)^{-1/2}$ and $r=\delta/t$. [Expanding the common factor](../../Lean/FiniteLevel/LevelExtractScalar.lean), the scalar remaining after the Hessian is removed is exactly $V_{R,j}$ times

```math
 (2\ell^3+1)\big(\log c_{\mathrm{Haar}}+3\log t+\log Z_r\big)
      -3\log\mathrm{normal}(1/t^2).
```

All scalar terms therefore contribute a single common slope in $v_R$, even if their sum is large. [The microscopic log modulus](../../Lean/FiniteLevel/LevelExtractSum.lean) is $k\log|\det D(1)|$. The [free pressure estimate](../../Lean/FiniteLevel/BulkPressure.lean) supplies one more common slope and an absolute remainder at most

```math
 200\cdot216\,k\,(H\ell^n)^3 \exp(-c H\ell^n)
```

for the fixed positive decay rate $c$ of that estimate. [This remainder tends to zero](../../Lean/FiniteLevel/LevelExtractVanish.lean) at fixed grid and level, uniformly over the target shapes. It can be charged twice at $E(\log k)^4/8$ when subtracting the central reference.

## Signed price and the gap

Let $a_{R,n}$ denote the terminal density at the identity field and $Z_{B,n}$ the actual signed central cap integral. In addition to (1) it suffices to prove

```math
 |Z_{B,n}|\ge |a_{B,n}|\,\exp(-E(\log k)^4).
```

[Anchoring at the central vacuum](../../Lean/FiniteLevel/LevelExtractCenter.lean) chooses the intercept so that the common affine baseline there is $\log|a_{B,n}|$. [Recovery of the original input](../../Lean/FiniteLevel/LevelExtractInput.lean) leaves the records in their physical normalization. No smallness of the whole high integral at fixed volume was assumed.

[Shells.fourth](../../Lean/FiniteLevel/LevelShellsCriterion.lean) needs these results together with the incoming chart estimates and the accurate count and five- or eight-shape deficit on arbitrarily fine common meshes. The central price controls cancellation. The count and deficit need separate, finer accuracy. The conditional conclusion is the infinite-volume clover construction at the selected finite level, with the gap requiring the same trial visibility test as before. The [per-site bound](HIGH-MODULUS.md) alone loses the volume factor and does not imply (1).
