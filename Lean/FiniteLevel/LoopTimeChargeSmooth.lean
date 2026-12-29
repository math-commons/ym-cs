import LoopTimeChargeFrame
/-!
# Continuity of the reconstructed Haar frames and inverse twist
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

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma follow_cont : Continuous (fun z : G × (Fin (n+1) → G) => follow z.1 z.2) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.induction with
  | zero => exact continuous_fst
  | succ i ih =>
    simp_rw [follow_succ]
    exact ih.mul ((continuous_apply i.castSucc).comp continuous_snd)

lemma closing_cont : Continuous (fun z : G × (Fin (n+1) → G) => closing z.1 z.2) :=
  by
    have c := follow_cont (n:=n) (G:=G)
    unfold closing
    fun_prop

lemma physical_twist_cont (r : G) :
    Continuous (fun z : G × (Fin (n+1) → G) => twist r (follow z.1 z.2) z.2) := by
  have c := follow_cont (n:=n) (G:=G)
  unfold twist
  fun_prop

end Charge

#print axioms Charge.follow_cont
#print axioms Charge.closing_cont
#print axioms Charge.physical_twist_cont

end YMCS.Torus.WilsonLoop.Time
