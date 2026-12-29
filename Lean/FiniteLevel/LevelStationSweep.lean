import LevelStationBlocks
/-!
# The whole contour stays inside twice the original radius about the new center
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
omit [Fintype ι] in
include s in
theorem swept (hr : 0 < r) (Y : ι → Cut.Space)
    (hy : Y ∈ Bend.sweep (path u v hr) (Metric.closedBall 0 r)) (i : ι) :
    ‖(Y - source u v) i‖ ≤ 2*r := by
  obtain ⟨t,⟨lo,hi⟩,x,hx,e⟩ := hy i
  let p := path u v hr i
  have a : 0 ≤ p.χ x := (unit Colour.Triple).nonneg
  have b : p.χ x ≤ 1 := (unit Colour.Triple).le_one
  have eq : (Y - source u v) i = Cut.inject x + (p.χ x * t - 1) • p.q := by
    rw [Pi.sub_apply,e,Contour.Shift.motion,smul_smul,sub_smul,one_smul]
    change Cut.inject x + (p.χ x * t) • p.q - p.q = _
    abel
  have hq : ‖p.q‖ ≤ η*r := (q_bound short _ _).trans (s.size i)
  have h : |p.χ x * t - 1| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  exact (add_le_add ((short x).trans hx) (mul_le_mul h hq (norm_nonneg _) zero_le_two)).trans
    (by nlinarith [s.lim])

#print axioms swept

end Station

end YMCS.Level.PureGuard
