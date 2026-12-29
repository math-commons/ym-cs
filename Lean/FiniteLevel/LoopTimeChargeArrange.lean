import LoopTimeChargeTransport
/-!
# Moving the twist from the determinant to the plaquette action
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

variable {X G : Type} [Group G] [Group X] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsTopologicalGroup X] [CompactSpace X] [CompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {n : ℕ}

variable {K D : Rows X n → Rows G n → ℂ} {f : G → ℂ} [ν.IsMulRightInvariant]

lemma arrange (u : Continuous f) (a : Continuous K.uncurry) (b : Continuous D.uncurry)
    (r : G) {t : ℂ} (w : ∀ g, t * f g = f (r^(n+1)*g)) :
    t * (∫ g, f g * (∫ x, ∫ h, K x (between h g) * D x (twist r h (between h g))
      ∂(iid ν (n+1)) ∂(iid μ (n+1))) ∂ν) =
    ∫ x, ∫ e, ∫ v, f (closing e v) * (K x (twist r⁻¹ (follow e v) v) * D x v)
      ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1)) := by
  rw [← integral_const_mul]
  simp_rw [← mul_assoc t,w,← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact transport ν u (K:=K x) (D:=D x)
      (a.comp (continuous_const.prodMk continuous_id))
      (b.comp (continuous_const.prodMk continuous_id)) r
  · apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    apply Bridge.cont
    have z : Continuous (fun t : (G × Rows X n) × Rows G n => between t.2 t.1.1) :=
      between_cont.comp (f:=fun t : (G × Rows X n) × Rows G n => (t.1.1,t.2)) (by fun_prop)
    have d : Continuous (fun t : (G × Rows X n) × Rows G n => twist r t.2 (between t.2 t.1.1)) := by
      unfold twist
      fun_prop
    exact (u.comp (f:=fun t : (G × Rows X n) × Rows G n => r^(n+1)*t.1.1) (by fun_prop)).mul
      ((a.comp ((continuous_snd.comp continuous_fst).prodMk z)).mul
        (b.comp ((continuous_snd.comp continuous_fst).prodMk d)))

end Charge

#print axioms Charge.arrange

end YMCS.Torus.WilsonLoop.Time
