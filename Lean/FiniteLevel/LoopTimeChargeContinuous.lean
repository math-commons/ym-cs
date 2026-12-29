import LoopTimeChargeExpand
/-!
# Continuity on independent rows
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

variable {X G : Type} [Group G] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ}

abbrev Rows (X : Type) (n : ℕ) := Fin (n+1) → X

lemma kernel_cont {act : G → X → X} {K : X → X → ℂ}
    (c : Continuous act.uncurry) (a : Continuous K.uncurry) :
    Continuous (fun z : Rows X n × Rows G n => kernel act K z.1 z.2) := by
  unfold kernel
  refine continuous_finsetProd _ (fun i _ => ?_)
  exact a.comp (f:=fun z : Rows X n × Rows G n =>
    (z.1 (finRotate _ i),act (z.2 i)⁻¹ (z.1 i)))
    ((by fun_prop : Continuous (fun z : Rows X n × Rows G n => z.1 (finRotate _ i))).prodMk
      (c.comp (f:=fun z : Rows X n × Rows G n => ((z.2 i)⁻¹,z.1 i)) (by fun_prop)))

lemma spin_cont [DecidableEq J] {ρ : G → Mat J} {M : X → Mat J}
    (q : Rotation G J ρ) (b : Continuous M) :
    Continuous (fun z : Rows X n × Rows G n => spin ρ M z.1 z.2) := by
  simp only [spin,reverse_eq]
  have a := continuous_matrix q.smooth
  apply Continuous.matrix_trace
  exact rprod_cont.comp (f:=fun z : Rows X n × Rows G n =>
    fun i => ρ (z.2 i)⁻¹ * M (z.1 i)) (by fun_prop)

end Charge

#print axioms Charge.kernel_cont
#print axioms Charge.spin_cont

end YMCS.Torus.WilsonLoop.Time
