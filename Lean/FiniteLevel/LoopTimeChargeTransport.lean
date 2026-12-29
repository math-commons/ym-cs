import LoopTimeChargeContinuous
/-!
# The inverse twist transported by independent physical time links
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {G : Type} [Group G] {n : ℕ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

variable [ν.IsHaarMeasure]

variable [ν.IsMulRightInvariant]

lemma transport {f : G → ℂ} (u : Continuous f) {K D : Rows G n → ℂ}
    (a : Continuous K) (b : Continuous D) (r : G) :
    (∫ g, ∫ h, f (r^(n+1)*g) * (K (between h g) * D (twist r h (between h g)))
      ∂(iid ν (n+1)) ∂ν) =
    ∫ e, ∫ v, f (closing e v) * (K (twist r⁻¹ (follow e v) v) * D v)
      ∂(iid ν (n+1)) ∂ν := by
  let B (e : G) (v : Rows G n) :=
    f (closing e v) * (K (twist r⁻¹ (follow e v) v) * D v)
  have c : Continuous B.uncurry :=
    (u.comp closing_cont).mul ((a.comp (physical_twist_cont r⁻¹)).mul (b.comp continuous_snd))
  rw [shift_integral ν r (fun g w v => f g * (K w * D v)),← cocycle ν c]
  simp only [B,seal_restore,restore]

end Charge

#print axioms Charge.transport

end YMCS.Torus.WilsonLoop.Time
