# Recovering the local fields by single-field transport

[Main implication](../../Lean/Observables/PacketTests.lean) · [Two-grid equivalence](GRIDS.md)

## Current boundary

The Lean theorem `packet_construction` takes $\tau>0$, two sufficiently large odd coprime factors $l,m$ and any integer level $k$. It supplies actual analytic parameters for the signed histories. **If** `PacketTests` holds for the two factors at $|k|$, the full `FixedTorusLimit` holds at $k$ for every physical coupling and reference length. The conclusion includes the means and arbitrary ways of approximating the periods and the separated sites.

The one-field update and its analytic correction are now constructed on each recorded step from ordinary input Taylor bounds. This page describes the underlying product criterion. Stationary interval estimates suffice to propagate the required sizes and fine-minus-coarse cancellation.

## Test to prove

Fix the order $n\ge 2$ and labels, and a small balanced test as in [GRIDS](GRIDS.md). The fine cutoff has counts $M l^D$ and inverse coupling $u l^D$, where $(u,D)\to(F,\infty)$. Use one nested history ending at some fixed grid $M l^{h_0}$, possibly much finer than $M$. Count levels $h$ upward from that stop, so the coupling at level $h$ is $H_h=u l^{h_0+h}$. Compare the observations at $j+1$ and $j$, for all sufficiently large $j<D$. The initial marked grid is at $h=j+1-h_0$.

For each distinguished label $i$, put $w_i=2^{-j}$ and $w_a=1$ for all other labels. At the initial marked grid the fields must be the actual insertions $H_a-z_a$. The constants $z_a$ can depend on $i$ and on the history. They are chosen once for all subsets. In the following, $H_h$ with a level index denotes the inverse coupling.

Find constants $K,G\ge1$ so the fields at level $h$ are measurable, gauge invariant, and bounded in magnitude by

```math
 b_{a,h}=K G^h w_a.
```

The constants must be independent of the cutoff, $j$ and nearby $u$. This formulation permits fixed geometric growth on the way back to the cutoff. For instance, a bound $C H_h^4$ for ordinary fields and $C H_h^4 l^{-(j+1-h_0-h)/2}$ for the distinguished one suffices for the size inequality. One can take $G=2l^4$ and increase $K$ at the fixed stop since $l\ge 32$. The same scaling must cover the chart estimates below.

At each step from $h+1$ to $h$, write $J$ for the retained input density and $Q$ for the actual accepted kernel. Denote the incoming fields by $f_a$ and outgoing ones by $g_a$. At **each flat output** $V$ prove the following.

1. For each $a$, prove $Q(f_aJ)(V)=g_a(V)QJ(V)$. This is the one-field update, including its future scalar subtraction.
2. Use one common conditional chart for all the incoming fields. On it $f_a/b_{a,h+1}$ must be the sum of a constant of modulus at most one and a tagged series. The unmarked action and these series must obey the [countable row bound](../../Lean/Regulator/CountableRows.lean) with a three-dimensional single-site space, strict parameter slack $t<u_{\rm row}$, and the support and weight tests in [PacketStep](../../Lean/Observables/PacketStep.lean). Each mark has its own auxiliary index, appearing exactly on terms of its own series. For a term of diameter bound $D_\alpha$ require $|v_\alpha|e^{\sigma D_\alpha}\le 1$. For separation $s$ between those auxiliary indices require $\sigma s\ge 2\delta H_h$. Here $\delta>0$ is fixed for the physical test.
3. The chart must give the actual accepted integral for every bounded measurable gauge-invariant probe. Precisely, [OnPacket](../../Lean/Observables/PacketChart.lean) requires a map from the conditioned product space, whose normalized tilted law applied to such a probe and multiplied by $QJ(V)$ gives the accepted integral. The field identities on this space need hold only almost everywhere. If the accepted integral vanishes on all these probes, a separate zero case is available. A zero of $QJ$ alone would be insufficient.

The conditions are encoded in [Carries](../../Lean/Observables/PacketHistory.lean) and [Passes](../../Lean/Observables/PacketControl.lean). `StartMark` records the input grid, law and actual fields, never a list of desired moment values. The tagged representation must recover the given fields before averaging. Uniform bounds only on conditional derivatives of the partition function would not provide this identification.

## Why the rates and volumes are compatible

The [allowance theorem](../../Lean/Observables/PacketSupply.lean) permits arbitrarily high fixed stops. For any $\varepsilon>0$, take the boxes sufficiently small and write $c$ for the common lower side in the balance condition. Near $F$, each count divided by its coupling lies in $[c/8,c]$ on every grid, so $v\le c^3$. Separation at the target is greater than $`t_*=c/(4(n+1))`$. The rate can be chosen with

```math
 0<\delta\le \varepsilon t_*,\qquad \delta\le d/8,\qquad C v\le \delta .
```

Here $d,C$ are the domain and mass rates of the same history. In particular the output mass is at most $e^{R+\delta H_h}$ relative to $|Z|$, where $R$ is independent of $h,j,D$. The proof in [PacketVolume](../../Lean/Observables/PacketVolume.lean) uses only cubic volume and linear separation. `OpenTransport.tests` explains how to use this supply. It is also enough to establish the updates for one permissible choice of constants and histories, as in `PacketTests`.

## Verified summation

[PacketPrice](../../Lean/Observables/PacketPrice.lean) uses [TagMoment.moments](../../Lean/Regulator/TagMoment.lean) and $(t/u_{\rm row})^2\le1$. For any subset $T$, [PacketStep](../../Lean/Observables/PacketStep.lean) gives

```math
 \left|Q\left(J\prod_{a\in T} f_a\right)(V)-QJ(V)\prod_{a\in T}g_a(V)\right|
 \le |QJ(V)|\left(\prod_{a\in T} b_{a,h+1}\right)
       2n e^{2n} e^{-2\delta H_h}.
```

Each subset uses the same chart. There is no assumption of conditional independence. Applying the integrated estimate gives the price

```math
 \left(\prod_{a\in T} b_{a,h+1}\right)(5+2n e^{2n+R})e^{-\delta H_h}
```

for the difference of the unrestricted normalized readings. This is [PacketIntegral](../../Lean/Observables/PacketIntegral.lean). Choose $0<r\le H_0\le U$ fixed across all refinements. The cost divided by $\prod_{a\in T}w_a$ is summable over all $h$ because

```math
 \sum_{h\ge0}(G^n)^{h+1}e^{-\delta r l^h}<\infty .
```

[PacketTail](../../Lean/Observables/PacketTail.lean) proves this by a ratio estimate. [PacketBudget](../../Lean/Observables/PacketBudget.lean) propagates the volume comparison and [PacketBound](../../Lean/Observables/PacketBound.lean) telescopes the actual signed integrals. The terminal contribution costs at most $K^n(1+e^{R+\delta U})$ after the same division.

For nonempty subsets the total constant can be enlarged to $B^{|T|}$, while the empty product is exactly one. [PacketStart](../../Lean/Observables/PacketStart.lean) therefore gives the shifted-moment test directly on the unrestricted fine observation. Centering and summing over distinguished marks give $n2^n B^n 2^{-j}$. The tail is uniform in $D$ and $u$. The fixed observation limit takes care of each fixed $j$, and the [two-grid equivalence](GRIDS.md) finishes the implication.
