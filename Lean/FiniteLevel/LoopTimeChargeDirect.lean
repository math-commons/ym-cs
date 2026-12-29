import LoopTimeChargeSpinTest
/-!
# Moving the plaquette twist exactly to the determinant at each angular value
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
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]

lemma direct_swap {f : G → ℂ} (u : Continuous f) {K D : Rows G n → ℂ}
    (a : Continuous K) (b : Continuous D) (r : G) {t : ℂ}
    (h : ∀ g, t * f g = f (r^(n+1)*g)) :
    (∫ e, ∫ v, f (closing e v) * (K (twist r⁻¹ (follow e v) v) * D v)
      ∂(iid ν (n+1)) ∂ν) =
      t * ∫ e, ∫ v, f (closing e v) * (K v * D (twist r (follow e v) v))
        ∂(iid ν (n+1)) ∂ν := by
  let B (e : G) (v : Rows G n) :=
    f (closing e v) * (K v * D (twist r (follow e v) v))
  have c : Continuous B.uncurry :=
    (u.comp closing_cont).mul ((a.comp continuous_snd).mul (b.comp (physical_twist_cont r)))
  rw [← transport ν u a b,← cocycle ν c]
  simp only [B,seal_restore,restore,← h,mul_assoc,integral_const_mul]

end Charge

#print axioms Charge.direct_swap

end YMCS.Torus.WilsonLoop.Time
