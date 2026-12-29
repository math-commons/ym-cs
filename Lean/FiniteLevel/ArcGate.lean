import ArcSite
import DiskGate
/-!
# Equivalent lattice criteria with the reduced aspect
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
variable {l : ℕ} {c : Free.Span}

theorem EnoughAt.partition_iff (e : EnoughAt r n) (i : 0 < n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r := by
  refine ⟨e.partition i,fun h => ?_⟩
  have b : (r:ℝ) < testPrice r := by unfold testPrice; linarith
  obtain ⟨m,q⟩ := (late_bound h b (n:=n) (thin i)).exists
  exact ⟨m,q.frequently⟩

theorem EnoughAt.wall_iff (e : EnoughAt r n) (i : 0 < n) :
    pinned l r n ↔ ThermalBound.Scalar l r := by
  refine ⟨e.wall i,fun s => ?_⟩
  obtain ⟨m,z⟩ := (late_bound s (show (r:ℝ) < r+1/4 by linarith) (n:=n) (thin i)).exists
  have p := testPrice_pos r
  have b : 1/testPrice r*((r:ℝ)+1/4) < 1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one p]
    unfold testPrice
    linarith
  exact ⟨m,((z.and (part_positive _ (grid_even m) l n 2)).mono
    fun _ t => Wall.bound_win_below (one_div_pos.mpr p) b t.1 t.2).frequently⟩

def threshold (r : ℕ) := height r (demand r)

theorem partition (o : 0 < r) (a : threshold r ≤ n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r :=
  (trigger o a).partition_iff ((height_pos _ _).trans_le a)

theorem wall (o : 0 < r) (a : threshold r ≤ n) :
    pinned l r n ↔ ThermalBound.Scalar l r :=
  (trigger o a).wall_iff ((height_pos _ _).trans_le a)

def either (l r n : ℕ) := passes l n (testPrice r) ∨ pinned l r n

theorem criterion (o : 0 < r) (a : threshold r ≤ n) :
    either l r n ↔ ThermalBound.Scalar l r := by
  rw [either,partition o a,wall o a,or_self]

theorem plane (o : 0 < r) (a : threshold r ≤ n) (u : either l r n) : Constructed l :=
  construct ((criterion o a).mp u)

theorem gap (o : 0 < r) (a : threshold r ≤ n) (u : either l r n)
    (v : LocalPair.signal l c m) : GapAt l r := v.gap ((criterion o a).mp u)

#print axioms EnoughAt.partition_iff
#print axioms EnoughAt.wall_iff
#print axioms partition
#print axioms wall
#print axioms criterion
#print axioms plane
#print axioms gap
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
