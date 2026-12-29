# A one-sided finite-mesh criterion on the five boxes

[Lean theorem](../../Lean/FiniteLevel/JensenBoxes.lean) · [Single-square alternative](../continuum/SQUARE.md) · [Wilson identities](WILSON-PROOF.md)

For the same Wilson schedule and level as in the [ordinary five-box test](../../Lean/FiniteLevel/WilsonBoxes.lean), let $F_{abc}$ be the log of the signed partition value on $(aR,bR,cR)$ at one common spacing. Use

$$
 J=F_{111}+3F_{113}+3F_{133}+F_{333}-8F_{222},
 \qquad \gamma=\frac{8F_{111}-F_{222}}7.
$$

**Sufficient input.** At a fixed rank ceiling $r\ge1$, prove simultaneously on arbitrarily fine meshes

$$
 e^\gamma\le r+\tfrac18,\qquad
 J\le 2^{-130}(r+1)^{-9}.
$$

[Schedule.JensenTest.plane](../../Lean/FiniteLevel/JensenBoxes.lean) proves the infinite-volume construction. **JensenTest.gap** additionally uses a nonstationary mixed-clover signal. There is no assumption about a translated observable, continuity of noninteger lattice periods, or an identified ground multiplicity. The two interacting bounds are open. The original direct fit permits larger individual residuals and remains available.

## Positivity and integer pinning

With $V_{xy}=F_{1xy}+F_{3xy}-2F_{2xy}$ and $H_{xy}=2F_{1xy}-F_{2xy}$, the [decompositions](../../Lean/FiniteLevel/MeshDeficit.lean) read

$$
 J=V_{11}+V_{13}+V_{31}+V_{33}+2V_{12}+2V_{32}+4V_{22},\qquad
 7\gamma=4H_{11}+2H_{12}+H_{22}.
$$

Every term is nonnegative by ordinary transfer. Every $V$ on the three-by-three grid is at most $J$ by symmetry. The [single-site argument](../../Lean/FiniteLevel/WilsonStripe.lean) now fixes $x=1,2$ and runs the other side from $L$ sites to $2L$ sites, with $L=H\ell^j$.

* At time lengths $1,2,3$, [midpoint convexity](../../Lean/FiniteLevel/MeshChord.lean) bounds the difference of the actual log from the linear interpolation of the two endpoints between $-J$ and $0$. This uses the third reading at $3L$.
* The resulting [strip](../../Lean/FiniteLevel/MeshStripe.lean) has transverse bend at most $3J$. Its log multiplicity differs by at most $2J$ from the linear interpolation of the two endpoint multiplicities in log units.
* A [rounded multiplicity](../../Lean/FiniteLevel/MeshRound.lean) $d>0$ exists at each site, with log error at most $48J$. Thus the exponential of the interpolated log is within $1/4$ of an integer, using the count ceiling and $e^{H_{xy}}\le(r+1)^7$ at these endpoints.
* For $L\ge28(r+1)^8$ adjacent interpolated exponentials differ by at most $1/4$. The [same integer](../../Lean/FiniteLevel/RayConstancy.lean) works across the entire strip. [MeshFine](../../Lean/FiniteLevel/MeshFine.lean) accounts for the explicit threshold, which every schedule reaches.

Consequently $|H_{11}-H_{12}|,|H_{12}-H_{22}|\le100J$. With the two differences denoted by $u,v$, the three [exact residual identities](../../Lean/FiniteLevel/DeficitRows.lean) are

$$
\begin{aligned}
7e_{113}&=7V_{11}-6u-2v,\\
7e_{133}&=7V_{13}-7V_{11}+14V_{21}+4u-8v,\\
7e_{333}&=7J-21V_{13}-42V_{21}+6u+30v.
\end{aligned}
$$

These give the [ordinary fit](../../Lean/FiniteLevel/CellTargets.lean) with room to spare. This proof takes place before the cutoff is removed. The continuum five-box test uses real-period continuity and a different count measurement. Here $J$ equals eight times its Jensen deficit.
