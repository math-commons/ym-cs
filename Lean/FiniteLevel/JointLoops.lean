import JointMoment
/-!
# A sixth-root growing Wilson moment criterion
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

open Pack (finiteRank)

lemma flexible (a : 2 ≤ Collective.price n) (h : pinned l ⌈Collective.price n⌉₊ n) :
    ThermalBound.Scalar l (relaxed ⌈Collective.price n⌉₊) :=
  gate (Nat.succ_pos _) (include_rank _) (Collective.fit a) le_rfl
    (Or.inr ⟨testPrice_pos _,h⟩)

def trial (n : ℕ) := ⌈Collective.price n⌉₊

lemma large (q : finiteRank l) : ∀ᶠ n in atTop, universal l (trial n) n := by
  obtain ⟨r,_,h⟩ := q
  filter_upwards [Collective.growing.eventually (eventually_ge_atTop (r:ℝ)),
    eventually_gt_atTop 0] with n g v
  have a : (r:ℝ) < (trial n:ℝ)+1/4 := by
    have b : (r:ℝ) ≤ trial n := g.trans (Nat.le_ceil _)
    linarith
  filter_upwards [late_bound h a (n:=n) (thin v)] with m w
  filter_upwards [w,part_positive _ (grid_even m) l n 2] with j d p
  exact fun _ C => find d p C

theorem sufficient (w : ∃ᶠ n in atTop, pinned l (trial n) n) : finiteRank l := by
  obtain ⟨n,a,b⟩ := (w.and_eventually (Collective.growing.eventually (eventually_ge_atTop 2))).exists
  exact ⟨_,Nat.succ_pos _,flexible b a⟩

theorem prescribed_growth (C : ∀ n m j, Fin k → Spatial (spatial n m j)) :
    (∃ᶠ n in atTop, fixed l (trial n) n (C n)) ↔ finiteRank l := by
  refine ⟨fun g => sufficient (g.mono fun _ h => h.succeeds.pinned),fun q => ?_⟩
  refine ((large q).mono fun n d => ?_).frequently
  obtain ⟨m,z⟩ := d.exists
  exact ⟨m,pigeon (z.mono fun j a => a k (C n m j))⟩

#print axioms flexible
#print axioms large
#print axioms sufficient
#print axioms prescribed_growth
end Reduced
end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
