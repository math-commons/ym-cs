# Stationary sectors of the infinite-volume clover theory

[Exact partition](../../Lean/Observables/QuantizedExact.lean) · [Spectral decomposition](../../Lean/Observables/SectorEqual.lean) · [Four-strip bound](FOUR-STRIPS.md)

Work at coupling one and any nonnegative integer level. Assume the scalar estimate at some finite rank and take the complete clover reconstruction. Let $d$ be the **least** scalar rank ceiling. The statement concerns the unselected plane correlations obtained from growing comparable boxes. It makes no assumption that every thermal degree of freedom is visible to local clovers.

There are $m$ orthogonal projections $P_i$ on the whole clover space, resolving the identity and commuting with every time transfer. Write $\Omega$ for the empty word and $P$ for the stationary projection. Then

```math
 q_i=P_i\Omega,\qquad P_i P E=\mathbb C q_i,\qquad
 1\le m=\dim PE\le d,\qquad
 p_i=\|q_i\|^2=\frac{k_i}{d},\qquad k_i\in\mathbb N_{>0},\quad\sum_i k_i=d .
```

For instance $d=3$ and $m=2$ force weights $1/3,2/3$ up to order. When $m=d$ the weights are equal. The indices refer to the joint characters of the stationary clover algebra. This distinction matters when a thermal state is invisible to the probe family. The proof does not identify a full field algebra or classify all possible infinite-volume states.

## Why the algebra is commutative

Use the packet notation, with the inner product linear in the second slot. The bounded linear map $b\mapsto R_b$ acts on the full Hilbert space by

$$
 \langle X,R_bY\rangle=\langle V(X,Y),b\rangle .
$$

Here $V(X,Y)$ is the stationary vector of a signed reflected pair. We have $R_{Pb}=R_b$, $R_\Omega=I$, $R_b\Omega=Pb$. These [unit identities](../../Lean/Observables/SectorUnit.lean) and the two [ways to separate products](../../Lean/Observables/SectorSides.lean) give

```math
 R_a^*R_b=R_{R_a^*b},\qquad R_b R_Z=R_{R_{V(\Omega,Z)}^* b}.
```

For the first identity translate the first factor of $`a*_L X`$ far away and test against $R_bY$. One evaluation uses weak convergence to $R_aX$. The paired evaluation inserts the empty word in front of $Y$ and uses convergence of the stationary pair to $R_a V(X,Y)$. Testing the opposite slot gives the second identity for packets $Z$. The [algebra proof](../../Lean/Observables/SectorAlgebra.lean) takes $b=\Omega$ in each identity. The family is closed under adjoints, $`R_aR_b=R_{R_a b}`$ and $R_{V(\Omega,Z)}^*=R_Z$. Thus $R_bR_Z=R_ZR_b$. Density extends the result to all vectors.

## The joint lines

The [four-strip estimate](FOUR-STRIPS.md) gives finite dimension of $PE$. Simultaneously [diagonalize](../../Lean/Observables/SectorJoint.lean) the commuting symmetric maps $R_{V(X,X)}$ on that space. If a joint eigenvector is orthogonal to $\Omega$, it is orthogonal to every $R_{V(X,X)}\Omega=V(X,X)$. [Faithfulness](../../Lean/Observables/MultipleCone.lean) makes that vector zero. Each nonzero joint eigenspace is therefore a line with a nonzero component $q_i$ of $\Omega$.

The operators $P_i=R_{q_i}$ are [orthogonal projections](../../Lean/Observables/SectorProjection.lean) on all of $E$. The multiplication law reduces idempotence and disjointness to their action on the joint lines. Normality gives self-adjointness. The vectors $q_i$ form a [basis of the stationary space](../../Lean/Observables/SectorBasis.lean). In particular the [coordinate formula](../../Lean/Observables/SectorWeights.lean) is

```math
 \langle q_i,V(X,Y)\rangle=\langle P_iY,P_iX\rangle,\qquad
 \langle q_i,V(X,X)\rangle=\|P_i X\|^2 .
```

## What changes for the spectrum

For fixed $t$, let $S_i(t)$ consist of real numbers $a$ for which unit vectors in $P_iE$ have arbitrarily small residual $`\|(T(t)-a)v\|`$. The global approximate spectrum is the [union](../../Lean/Observables/SectorOccurs.lean) of these sets. Each $S_i(t)$ is [closed under multiplication](../../Lean/Observables/SectorAddition.lean), hence transfer energies in the same sector add.

Indeed the [extracted stationary vector](../../Lean/Observables/SectorExtract.lean) of an approximate sequence in that sector has nonzero $i$ coordinate. For stationary $b,c$, the $i$ component of $R_b c$ survives precisely when both $i$ components survive. This [overlap test](../../Lean/Observables/SectorOverlap.lean) keeps the index through the product construction. For $m=1$ any two positive energies add and give an essential approximate value. For $m>1$ there is no such conclusion here for unrelated sectors. Every positive integer multiple of a surviving sharp gap is present at any rank.

## Two independent bounds on the probabilities

The [tested four-strip inequality](../../Lean/Observables/SectorStripTest.lean) allows a stationary test $b$ in the trace. Use the same finite linear combination realizing $q_i$ in each row, and set $b=q_i$. The left side is the squared trace of the Gram matrix. The right side is $`d\|q_i\|^2`$ times its squared Frobenius norm. This rank-one Gram matrix is nonzero, giving [the direct floor](../../Lean/Observables/SectorFloor.lean) $p_i\ge 1/d$. It already implies [equality at saturation](../../Lean/Observables/SectorEqual.lean).

The stronger three-length proof gives integrality even away from saturation. Both proofs are conditional on the scalar input. Existence of an excited clover state is a separate [strict signal](ELEMENTARY-SIGNAL.md) problem.
