import JointHybrid
import MomentSpread
/-!
# The shorter aspect also works for prescribed spatial Wilson probes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
variable {n m j l r k : ℕ}


open ThinDisk
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open InfiniteBox

namespace Reduced
open ThinDisk.Collective

lemma min_pos (r : ℕ) : 0 < chosen r :=
  lt_min (Arc.height_pos _ _) (Collective.positive r r)

theorem prescribed (o : 0 < r) (w : chosen r ≤ n)
    (C : ∀ m j, Fin k → Spatial (spatial n m j)) :
    fixed l r n C ↔ ThermalBound.Scalar l r := by
  refine ⟨fun a => (Collective.wall o w).mp a.succeeds.pinned,fun h => ?_⟩
  obtain ⟨m,z⟩ := (eventually_all ((min_pos r).trans_le w) h).exists
  exact ⟨m,pigeon (z.mono fun j a => a k (C m j))⟩

variable (C : ∀ m j, Spatial (spatial n m j))

theorem single_iff (o : 0 < r) (h : chosen r ≤ n) :
    singlePass l r (n:=n) C ↔ ThermalBound.Scalar l r := by
  refine ⟨fun q => (Collective.wall o h).mp q.pinned,fun v => ?_⟩
  obtain ⟨m,u⟩ := (late_bound v (show (r:ℝ) < r+1/4 by linarith) (n:=n)
    (thin ((min_pos r).trans_le h))).exists
  exact ⟨m,((u.and (part_positive _ (grid_even m) l n 2)).mono
    fun j w => incompatible (C m j) w.1 w.2).frequently⟩

theorem no_gain (o : 0 < r) (h : chosen r ≤ n) (v : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ k, ∀ C : Fin k → Spatial (spatial n m j), ∀ S,
      excess (n:=n) (m:=m) (j:=j) l r C S ≤ 0 := by
  filter_upwards [Collective.failure o h v m] with j z k C S
  by_contra! q
  apply z.2
  apply (passes_iff n m j l).mp
  refine ⟨cell C S,cell_cont C S,fun X => ⟨cell_nn _ _ _,?_⟩,sub_pos.mp q⟩
  rw [← partition C X]
  exact single_le_sum (f:=fun T => cell C T X) (fun _ _ => cell_nn _ _ _) (by simp)

#print axioms min_pos
#print axioms prescribed
#print axioms single_iff
#print axioms no_gain
end Reduced
end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
