# Why one heavy Wilson fermion counts as one level

**Smooth-background calculation · paper argument.** This fixes the sign convention in the [introduction](../INTRODUCTION.md). The background is a prescribed smooth connection on a fixed torus in a periodic frame. Bounds below may depend on that connection. They do not supply a uniform estimate on quantum gauge fields.

Use Hermitian traceless $A$, curvature $dA+iA\wedge A$, fundamental color trace, and orientation $dx_0\wedge dx_1\wedge dx_2$. For the ordered links $U_j=I+ia A_j+O(a^2)$, write $D_A=D_W(U)$ and $D_0=D_W(1)$ with the [lattice conventions](../../Lean/Regulator/TorusRegulator.lean#L104). The log below is the branch defined by expanding near the free operator. We compute the sign in the log of the **weight**. An action defined by $e^{-S}$ has the opposite sign.

## The two terms that survive

The free spin symbol on the Brillouin torus is

$$
Q(p)=\left(2-\sum_{j=0}^2\cos p_j\right)I+
i\sum_{j=0}^2\gamma_j\sin p_j,
\qquad (\gamma_0,\gamma_1,\gamma_2)=(\sigma_2,-\sigma_1,\sigma_3).
$$

Its squared singular values are $1+2\sum_{i<j}(1-\cos p_i)(1-\cos p_j)$, between 1 and 25. Thus $\|D_0^{-1}\|\le1$, and its kernel decays exponentially in lattice units. For instance, expand $(D_0^\dagger D_0)^{-1}$ as a geometric series in $I-D_0^\dagger D_0/25$. Each power has finite propagation range proportional to its degree.

Set $E=D_0^{-1}(D_A-D_0)$. We have $\|E\|=O_A(a)$, and the number of sites is $O(a^{-3})$. Consequently

$$
\log\frac{\det D_A}{\det D_0}
=\operatorname{Tr}\left(E-\tfrac12 E^2+\tfrac13 E^3\right)+O_A(a).
$$

Expand the links to the same order. Exponential decay makes all fixed moments of the relative displacements summable. Winding terms cross a whole period and are exponentially small in its lattice length. These facts allow a local Taylor expansion of the background in the traces.

The term linear in $A$ vanishes by the color trace. The quadratic term at zero momentum also vanishes in the bulk. A constant commuting background simply translates the two color momenta in opposite directions in the free integral. By color invariance, testing all components along a single color generator determines the quadratic form.

This leaves one derivative in the quadratic term and zero derivatives in the cubic term. Higher terms cost at least $a^4$ per site. Proper cubic rotations and color invariance give the form

$$
\alpha\int\operatorname{tr}(A\wedge dA)
+b\int\operatorname{tr}(A\wedge A\wedge A).
$$

Under $\delta A=d\theta+i[A,\theta]$, the two integrals vary by $2i$ and $-3$ times the same integral $\int\operatorname{tr}\theta(dA\wedge A-A\wedge dA)$. Infinitesimal gauge invariance of the determinant therefore gives $2i\alpha=3b$.

## Fixing the coefficient by winding

Use constant noncommuting $A_j$ to read off $b$. Each directional part of $Q$ sees the shift $p_j\mapsto p_j+aA_j$. Terms with repeated directions have zero cubic color trace since a traceless Hermitian two-by-two matrix squares to a scalar. With $X_j=Q^{-1}\partial_jQ$, the coefficient per physical volume is

$$
\frac13\int\frac{d^3p}{(2\pi)^3}
\sum_{ijh}\operatorname{tr}_{\rm spin}(X_i X_j X_h)
\operatorname{tr}_{\rm color}(A_i A_j A_h)
=\frac{\nu}{\pi}\operatorname{tr}_{\rm color}(A_0 A_1 A_2),
\qquad
\nu=\frac1{24\pi^2}\int\operatorname{tr}_{\rm spin}(Q^{-1}dQ)^3 .
$$

The cube of the one-form denotes a wedge product. Normalizing $Q$ by its positive scalar modulus leaves this alternating trace unchanged. The resulting map $g=Q/\sqrt{\det Q}$ takes the momentum torus into SU(2). The three-form $\operatorname{tr}(g^{-1}dg)^3$ integrates to $24\pi^2$ on SU(2) with the orientation given by the three $i\gamma_j$ at the identity.

The only preimage of $-I$ is $p=0$. There $g^{-1}\partial_jg=-i\gamma_j$, so the degree is $\nu=-1$. Since the three-form $\operatorname{tr}(A\wedge A\wedge A)$ contributes $6\operatorname{tr}(A_0A_1A_2)$ per unit volume, we obtain $6b=-1/\pi$ and $\alpha=i/(4\pi)$. In particular,

$$
\log\frac{\det D_A}{\det D_0}
=\frac{i}{4\pi}\int\operatorname{tr}
\left(A\wedge dA+\frac{2i}{3}A\wedge A\wedge A\right)+O_A(a).
$$

Taking copies and conjugating for negative $k$ gives the signed integer in the weight. The [fixed-torus theorem](FIXED-TORUS.md) uses the full determinant at finite spacing, including configurations outside this expansion.
