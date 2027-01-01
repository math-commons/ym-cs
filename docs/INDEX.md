# Guide to the mathematics

Start with the [introduction to the construction](INTRODUCTION.md) for the physics conventions and the connection to OpenAI’s Yang–Mills proof. The [claims report](../REPORT.md) gives the current theorems and outstanding estimates.

These selected research notes explain the arguments at different stages of development. Earlier notes may use stronger hypotheses or smaller tolerances. The current statements in Lean take precedence. The larger-square and spatial mean-square appendices are paper arguments. The separated-position application and the small-square activity theorem are formalized.

The library keeps the original flat module names. For example, use `import FixedTorusConstruction` even though the file lives in the Observables directory.

## Continuum fields and limits

* [Why one heavy Wilson fermion counts as one level](continuum/LEVEL.md) (smooth-background paper argument)
* [A parity-odd continuum pair on small fixed cubes](continuum/PARITY-PROOF.md) (paper proof and guide to the formalization)
* [Audit of signed inputs and a second Gaussian derivation](continuum/PARITY-AUDIT.md) and [direct check against the bare level-one integral](../Lean/Matching/BareRatioCheck.lean)
* [The complex coefficient for the normalized continuum correlation](../Lean/Matching/PhysicalParity.lean) and [strict signs](../Lean/Matching/ContinuumParity.lean)
* [Detecting the signed level with two clovers](continuum/PARITY.md)
* [Perturbative matching of the Gaussian Wilson response](continuum/MATCHING.md)
* [Reduction of the interacting comparison to one Gaussian remainder](continuum/FIELD-MATCHING.md)
* [The fixed-cube matching criterion](../Lean/Observables/ParityScalarTarget.lean) (library theorem)
* [Wilson slope and centered line integrals](continuum/ODD-COEFFICIENT.md) with separate numerical checks
* [Joint limit of the centered model](../Lean/Matching/CenteredValue.lean) and [full coefficient at levels 0 and ±1](../Lean/Matching/ContinuumSignature.lean)
* [Curl covariance estimates and the Gaussian remainder](continuum/GAUSSIAN-TAIL.md)
* [Partition of the actual remainder given four Wick identities](../Lean/Matching/WickPartition.lean) (checked Lean example)
* [Summing the three scale labels under geometric bounds](../Lean/Observables/ParityScalarSum.lean) (library theorem)
* [Master plan for the level-one parity test](continuum/PARITY-MASTER-PLAN.md) (historical plan)
* [The interacting remainder and the Wilson phase in the clover test](continuum/CLUSTER-REMAINDER.md)
* [Propagating the connected clover field through the interacting integral](continuum/PROPAGATION.md)
* [The first coarse integral when the separation also shrinks](continuum/FIRST-COARSE-LIMIT.md) (checked Lean example)
* [The fixed-torus continuum construction](continuum/FIXED-TORUS.md)
* [Osterwalder–Schrader axioms and the scope of reconstruction](OS-AXIOMS.md)
* [Removing the time period at fixed spatial size](continuum/CYLINDER.md)
* [Infinite volume and common time evolution for the six clovers](continuum/INFINITE-CLOVERS.md)
* [Three two-point values detect the entire excited clover sector](continuum/ELEMENTARY-SIGNAL.md)
* [Derivatives of the signed log partition function](continuum/TIME-DIFFERENCES.md)
* [Time derivatives of fixed-torus clover correlations](continuum/CLOVER-RESPONSE.md)
* [Removing the cutoff and time circle together](continuum/SIMULTANEOUS.md)
* [Thermal series for clover correlations](continuum/MARKED-TRACE.md)
* [Taking time to infinity first](continuum/ORDER.md)
* [Rank one and the order of limits](continuum/RANK-ONE-ORDERS.md)
* [Moving insertions and simultaneous removal of the two cutoffs](continuum/MOVING-PLANE.md)
* [Three partition functions on each growing square](continuum/SQUARE-SEQUENCE.md)
* [Off-diagonal clovers have no stationary component](continuum/MIXED-CLOVERS.md)
* [The bulk pressure is independent of the order of limits](continuum/BULK-PRESSURE.md)
* [Thermal entropy and the integrated second derivative](continuum/ENTROPY.md)
* [One square, a quantitative gap and the role of multiplicity](continuum/SQUARE.md)
* [The clover gap from five readings per trial](continuum/EXACT-GAP.md)
* [One extra time period at rank two](continuum/TWO-ORDERS.md)
* [A finite-box test for a nonzero clover excitation](continuum/FINITE-SIGNAL.md)
* [Detecting an excitation when the low band splits](continuum/SPLIT-SIGNAL.md)
* [At most one stationary clover dimension per unit of thermal rank](continuum/FOUR-STRIPS.md)
* [A one-step test for the six clover products](continuum/LOCAL-ROWS.md)
* [Comparing the two clovers using ordinary plaquettes](continuum/PLAQUETTES.md)
* [Two compatible grids suffice for all fixed tori](continuum/GRIDS.md)
* [Recovering the local fields by single-field transport](continuum/PACKETS.md)
* [Stationary sectors of the infinite-volume clover theory](continuum/SECTORS.md)
* [What one rectangle tells us about the time spectrum](continuum/VOLUME.md)

## Finite-size estimates and marked paths

* [A one-sided finite-mesh criterion on the five boxes](finite-level/JENSEN.md)
* [A finite-size test using only the central cube as reference](finite-level/SHELL-COMPARISON.md)
* [Shifted Wilson traces at a fixed cutoff](finite-level/WILSON-PROOF.md)
* [Wilson readings around their stationary values](finite-level/WILSON-MARKED-BASE.md)
* [Uniform clearing of physical Wilson products](finite-level/WILSON-MARKED-COVER.md)
* [The size of the signed high integral](finite-level/HIGH-MODULUS.md)
* [Angular control at every depth from the incoming charts](finite-level/LATER-ANGULAR.md)
* [One signed lower bound on the central cube](finite-level/CENTER-PRICE.md)
* [A one-cube excitation criterion](finite-level/ONE-CUBE.md)

## Clover estimates at fixed level

* [Clover estimates on signed histories](clover/CLOVER.md)
* [Five-box precision and the cost of aspect](clover/PRECISION.md)
* [Testing the signed variation at the terminal scale](clover/CANCELLATION.md)
* [Reflection positivity, noise dissipation and the actual predictor](clover/REFLECTION.md)
* [A linear degree test and the conditional marginal that suffices](clover/SCALAR.md)

## Wilson square correlations

* [Wilson histories and actual uncut expectations](wilson/WILSON.md)
* [A nonzero Wilson signal from translated trials](wilson/SIGNAL.md)
* [The directed energy interval and lattice differences](wilson/SIGNAL-ENERGY.md)
* [The sharp square and its fixed momentum components](wilson/VISIBILITY.md)
* [The missing spectral measure and the test at one time](wilson/DECOMPOSITION.md)
* [A terminal flat-field argument for larger squares](wilson/FLAT.md)
* [Sharp Wilson pairs in spatial mean square](wilson/MOMENTUM.md)

## Spatial separation

* [Sharp spatial offsets for separated projections](wilson/SEPARATION.md)
