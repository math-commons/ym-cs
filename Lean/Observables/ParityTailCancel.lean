import ParityTailScale
/-!
# Cancellation in one plaquette orientation and colour at a time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}
open YMCS.Descent.First Real
variable {q : Setup l τ 0} {C μ D : ℝ}
open Torus.Prediction Torus.ParityClover YMCS.Triple
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {γ : ℝ}

def plaquette (x : Site M) (i j c : Axis) : Face M := (((x,i),c),j)

theorem sum_diff (v : Row M) (i j c : Axis) :
    ∑ x : Site M, diff v (plaquette x i j c) = 0 := by
  let a (i : Axis) (x : Site M) := v ((x,i),c)
  have b (i j : Axis) : ∑ x : Site M, a i (x + d M j) = ∑ x, a i x :=
    Equiv.sum_comp (Equiv.addRight (d M j)) (a i)
  change ∑ x : Site M, (a i x + a j (x + d M i) - a i (x + d M j) - a j x) = 0
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,b,b]
  ring

end Transport
open Transport
namespace Linked
variable (t : Linked r X ρ initial h) (j : Fin (h.n+1)) (T : (t.edge j).Core)

theorem high_symm (x y : Face (t.edge 0).first.grid) : t.highCov j T x y = t.highCov j T y x := by
  unfold highCov Transport.gram
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem high_cancel (f : Face (t.edge 0).first.grid) (i k c : Axis) :
    ∑ x : Site (t.edge 0).first.grid, t.highCov j T f (Transport.plaquette x i k c) = 0 := by
  unfold highCov Transport.gram
  rw [← mul_sum,sum_comm]
  suffices ∀ u, ∑ x : Site (t.edge 0).first.grid, ∑ a, t.columnCurl j T u a f *
      t.columnCurl j T u a (Transport.plaquette x i k c) = 0 by
    simp_rw [this,sum_const_zero,mul_zero]
  intro u
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [← mul_sum]
  unfold columnCurl
  rw [sum_diff,mul_zero]

#print axioms Transport.sum_diff
#print axioms high_symm
#print axioms high_cancel
end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
