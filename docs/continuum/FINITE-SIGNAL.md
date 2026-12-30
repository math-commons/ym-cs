# A finite-box test for a nonzero clover excitation

[Full test on one mesh](../../Lean/Observables/ReadMesh.lean) · [Gap and excitation](../../Lean/Observables/ReadPhysical.lean) · [Converse](../../Lean/Observables/ReadNecessary.lean) · [Time evolution](INFINITE-CLOVERS.md) · [Build](../BUILD.md)

**Conditional result, 25 December 2026.** In the one-state case, two partition functions and four signed clover expectations at fixed physical sizes suffice for the joint infinite-volume construction, exponential clustering and a nonzero excited state. The test must pass on arbitrarily fine meshes. The project has yet to establish the inequalities for the interacting model.

For $d\ge2$ without a repeated spectrum, see [the split signal theorem](SPLIT-SIGNAL.md). That result keeps all marked measurements on one cube and adds two unmarked comparisons per doubling.

The [equivalence](../../Lean/Observables/ReadNecessary.lean) is

$$
 \exists n,\varepsilon\ \mathrm{Budget}(l,n,\varepsilon)
 \quad\Longleftrightarrow\quad
 \mathrm{Scalar}(l,1)\ \land\ \mathrm{Survives}(l).
$$

Here `Scalar` is the [one-state thermal condition](INFINITE-CLOVERS.md), which includes quantitative convergence of adjusted partition functions. The equivalence concerns that specific condition together with a nonzero excited sector. A local gap in some other representation need not imply these thermal asymptotics.

The cylinder excitation test uses two traces and four marked readings at one finite time scale, with a cutoff margin. At higher rank a separate unmarked lower bound checks multiplicity.

**Which excitation to test.** At every finite thermal rank, [three real two-point readings suffice](ELEMENTARY-SIGNAL.md). The excited clover sector is nonzero exactly when $C_{22}(2)-C_{22}(4)+C_{01}(2)>0$. Both contributions are nonnegative. Either a strictly positive mixed reading or a strict diagonal decrease will do.

The joint signed test combines one square of purity at least $0.90$ with three two-point readings on any growing mesh family. It gives $m_*R>0.1$ and a unique clover vacuum. The scalar test alone also works down to $0.898242$.

## One size and six readings

Use unit coupling, a fixed nonnegative integer level $l$, and the subtraction on a reference cube of side one. Choose an integer $n>0$ and put $R=n/3$. The large cube has physical side $2R$.

Choose a positive-time word $x$ of the six clover fields with mutually distinct insertion points. Let $\theta$ reflect time about zero. Form two lists of labeled positions

$$
 A=x\cup\theta x,\qquad B=(x+e_{\rm time})\cup\theta x .
$$

Only the positive-time copy moves by one physical unit. In each list separately, translate the entire configuration by the [fixed offset](../../Lean/Observables/BoxTranslations.lean#L65) whose component in direction $i$ is $1+\sum_j|p_{ji}|$ for the positions $p_j$ in that list. Require all translated coordinates to lie strictly between $0$ and $R$. Call the translated lists $A,B$ as well. This is [`placedPair`](../../Lean/Observables/ReadSignal.lean). The time reflection signs are identical in the two readings and have modulus one.

| Quantity | Measurement |
|---|---|
| $Z_1$ | Full partition function on $(R,2R,2R)$ with time first |
| $Z_2$ | Full partition function on the cube $(2R,2R,2R)$ |
| $V_A,V_B$ | Signed expectations on that cube of the two translated products |
| $W_A,W_B$ | Signed expectations on the same cube after reflecting each entire translated list into all eight octants and multiplying all eight copies |

For a single clover at one point, the last two rows respectively use two-point and sixteen-point functions. The eight copies have disjoint supports. Each insertion retains its reference subtraction. Take the modulus only after the signed expectation.

For example, the following slightly rounded sufficient test is convenient. Choose $H,K\ge0$, $0<\varepsilon\le1/64$ and a fixed slack $\gamma>0$. Require simultaneously

$$
\begin{aligned}
 1-Z_2/Z_1^2 &\le \varepsilon,\\
 |W_A|+\gamma&\le H^8,\qquad |W_B|+\gamma\le K^8,\\
 |V_A-V_B|&\ge 8(H+K)\varepsilon+\gamma .
\end{aligned}
$$

The [exact constant](../../Lean/Observables/ReadLimit.lean) in `Budget` is $72016/9375<8$. One may choose the same numerical slack in all three strict comparisons by taking the minimum of individual margins, in the declared units.

### Meaning of a shared mesh

[`Pass`](../../Lean/Observables/ReadMesh.lean) fixes the word, size and margins before the limit. Along the project's [fine mesh filter](../../Lean/Continuum/YMCSVolume.lean#L3058), at spacing $a$ set
$M=n(2\lfloor 1/(6a)\rfloor+2)$. Use counts $(M,2M,2M)$ and $(2M,2M,2M)$ in time-first notation. The [panel subtraction](../../Lean/Continuum/TorusStressPanel.lean#L20) cancels in the ratio. Use the same spacing and reference for all six measurements. [Place the marks](../../Lean/Observables/BoxWordCycle.lean#L61) by $\lfloor p_i/a\rfloor+1$ in each positive coordinate and use the project's exact lattice reflections for the other copies.

The inequalities must hold together arbitrarily far in refinement. Equivalently for a sufficient test, establish all the inequalities strictly on the fixed continuum tori. [Convergence with slack](../../Lean/Observables/ReadStrict.lean) then gives the joint lattice test. A single numerical run would require certified cutoff errors as well as integration errors.

### What passing implies

[`Budget.nontrivial`](../../Lean/Observables/ReadPhysical.lean) gives the [one-square theorem](SQUARE.md) with the additional conclusion that the orthogonal complement of the unique invariant line is nonzero. The time semigroup on that complement has norm at most $e^{-Ms}$ at every Euclidean time $s\ge0$, with

$$
             M=\frac1R\log\frac{32}{441\varepsilon}>0.
$$

The same rate works for all reflected clover products in the joint theory. The [time evolution and volume limit](INFINITE-CLOVERS.md) concern separated fields. This does not treat collisions or establish relativistic reconstruction.

## Proof of the finite error bound

### One reflected reading controls a word

Let $V(P)$ denote a clover expectation on a box and $W(P)$ the expectation with all eight reflected copies. On a fixed mesh let $W_T$ use just the copies in a subset $T$ of the eight corners. Reflection positivity gives $|W_T|^2\le |W_{T_0}||W_{T_1}|$, where $T_i$ fills both halves by copying half $i$. [Cyclic changes of axes](../../Lean/Observables/ReadFace.lean) let us do this in all three directions. Iterating gives the [word chessboard estimate](../../Lean/Observables/ReadChess.lean)

$$
                |W_T|^8\le |W(P)|^{|T|}.
$$

In particular, a bound $|W(P)|\le H^8$ controls the reflected pair by $H^2$. This scaling is important for a product of many normalized fields.

Enlarge one period from $c$ to $2c$ and keep the transverse periods fixed. Write $Z(c)$ for the unmarked partition function with that period. The [padding bound](../../Lean/Observables/ReadGrow.lean) and the [comparison bound](../../Lean/Observables/ReadCompare.lean) give

$$
 |W_{\rm new}|\le \frac{Z(c)^2}{Z(2c)} |W_{\rm old}|,\qquad
 |V_{\rm new}-V_{\rm old}|^2\le H^2
 \left|\frac{Z(c)Z(3c)}{Z(2c)^2}-1\right|.
$$

The first estimate propagates the full eight-copy bound. The second uses the reflected pair on the smaller box. Both follow on the signed regulator before passage to fixed physical periods. The appearance of $Z(3c)$ in the proof introduces no additional measured input.

### Summing all larger boxes

First take rank one. Set $J=51/50$. At each of the three extensions of a cube of side $2R$ to one of side $4R$, the [purity deficit](../../Lean/Observables/ReadEdges.lean) at time $R$ is bounded by $u=\varepsilon,2\varepsilon,4\varepsilon$, respectively, for the transverse periods then in use. All three values are at most $1/16$. The [doubled-time inequality](../../Lean/Observables/ReadThermal.lean) gives

$$
 0\le\frac{Z(2R)Z(6R)}{Z(4R)^2}-1
 \le\frac{Z(2R)^2}{Z(4R)}-1\le (4u/5)^2 .
$$

The first inequality comes from log convexity and the second from the decreasing heat sum after removal of the top exponential. Thus $H$ grows by a factor at most $J$ on each extension. The total change of the original word in the three extensions is bounded by

$$
  \frac45(1+2J+4J^2)H\varepsilon .
$$

[At the next scale](../../Lean/Observables/ReadBegin.lean) one can take $H'=J^3H$ and $\varepsilon'=14\varepsilon^2$. Their product contracts by a factor at most $1/4$ because $J^3\varepsilon\le1/56$. Sum the geometric series and use convergence on the resulting cubes. The [explicit estimate](../../Lean/Observables/ReadLimit.lean) is

$$
 |V_{\infty}(P)-V(P)|\le C(J)H\varepsilon,\qquad
 C(J)=\frac{16}{15}(1+2J+4J^2).
$$

It applies to any fixed product fitting the positive octant with the stated eight-copy bound. Apply it once to $A$ and once to $B$. The measured distance exceeds the sum of the two error bounds, so the infinite-volume readings differ.

### Why this detects an excitation

Let $v_x$ be the vector associated with $x$. Up to the same unit sign, the two limiting readings are $\langle v_x,v_x\rangle$ and $\langle v_x,T(1)v_x\rangle$. If they differ, the time difference $(I-T(1))v_x$ is nonzero and orthogonal to every invariant vector. Conversely, contraction gives

$$
 \Vert(I-T(1))v_x\Vert^2\le 2\ \mathrm{Re}\langle v_x,(I-T(1))v_x\rangle .
$$

Thus [two placements suffice](../../Lean/Observables/ReadSignal.lean). The argument works even when the invariant space has dimension greater than one.

For the [converse to the numerical test](../../Lean/Observables/ReadNecessary.lean), take a word with distinct limiting readings. Their finite-volume distance tends to a positive number. Under the scalar estimate the [initial deficit](../../Lean/Observables/ReadTiny.lean) is strictly below $`32\,\mathrm{pref}(d)e^{-\mu R}`$ at all large scales for a suitable $\mu>0$. The [octant bound](../../Lean/Observables/ReadOctet.lean) costs only polynomial growth in $n$. The resulting error goes to zero, so the strict finite-box test passes for every sufficiently large $n$ with suitable error budgets.

## Repeated spectra

For a complete thermal trace divisible into [exact blocks](../../Lean/Observables/SquareFactor.lean) of $d$ equal weights, apply the argument to $Z/d$ for the purity estimates. The marked data are still measured with the original signed regulator. The comparison ratio is unchanged and the padding ratio acquires a factor $d$. More generally, [`Pass.ranked`](../../Lean/Observables/ReadPhysical.lean) needs a positive heat trace in every direction after the log shift by $-\log d$. Use $1-dZ_2/Z_1^2$ in the deficit, $J\ge1$, $J^8\ge129d/128$, $\varepsilon\le1/64$, $J^3\varepsilon\le1/56$ and $C(J)$ in the signal threshold.

At $d=2$, [`paired`](../../Lean/Observables/ReadPhysical.lean) uses $J=9/8$, $\varepsilon\le1/80$ and $C(J)=133/15$. It gives an invariant dimension between one and four and a nonzero excited sector. Exact pairing for the actual regulator limit is open. For split bands the separate [asymptotic signal criterion](INFINITE-CLOVERS.md) still applies.

## Checking the proofs

Import `ReadNecessary` and open `YMCS.Marked.InfiniteBox.FiniteRead`. Inspect `budget_iff`, `Budget.nontrivial`, `Pass.ranked`, `estimate` and `late_budget`. The [example checker](../BUILD.md) replays the whole chain. The coefficient $8$ in the rounded test is a convenient enlargement of the proved constant.
