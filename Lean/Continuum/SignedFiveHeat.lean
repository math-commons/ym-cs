import SignedFiveCells
/-! The total Wilson energy of a subcube can be charged at each direct copy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {i : ℕ} {v : ℝ} {f : Probe}

def pointCost (U : Field N) (x : Site N) :=
  ∑ j : Axis, loss (face U x (j+1) (j+2))

def cost (m : ℕ) (U : Field N) := ∑ x : Slots m, pointCost U (atSlot N x)

lemma point_pos (U : Field N) (x : Site N) : 0 ≤ pointCost U x :=
  sum_nonneg fun _ _ => (loss_range _).1

lemma cost_pos (m : ℕ) (U : Field N) : 0 ≤ cost m U :=
  sum_nonneg fun _ _ => point_pos _ _

def Spends (r i m : ℕ) (v : ℝ) (f : Probe) :=
  ∀ U : Field (board r i), f.f (input U) ≠ 0 → v ≤ cost m U

lemma charged_copy (a : Spends r i m v f) (U : Field (board r i))
    (q : (fill r i f).f (input U) ≠ 0) (y : Slots i) :
    v ≤ ∑ x : Slots m, pointCost U (slotCopy r (y,x)) := by
  have b := open_copy U q (y 2).isLt
  have c := open_copy _ b (y 0).isLt
  have e := a _ (open_copy _ c (y 1).isLt)
  simp only [cost,pointCost,face_slide] at e
  refine e.trans_eq (sum_congr rfl fun x _ => ?_)
  unfold pointCost
  have ad (v x : Site (board r i)) : addr v x = x + v := rfl
  simp only [slotCopy,repeatSite,ad,add_assoc]

theorem copies_spend (h : 0 < i) (b : m ≤ r+1) (a : Spends r i m v f)
    (U : Field (board r i)) (q : (fill r i f).f (input U) ≠ 0) :
    (i:ℝ)^3 * v ≤ energy U := by
  have d : (∑ _ : Slots i, v) = (i:ℝ)^3 * v := by simp [Slots,Axis]
  rw [← d]
  refine (sum_le_sum fun y _ => charged_copy a U q y).trans ?_
  rw [← Fintype.sum_prod_type' (fun y x => pointCost U (slotCopy r (y,x)))]
  rw [← sum_image (slot_inj h b).injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => point_pos U i))

end YMCS.Marked.Shell.LocalPhase
end
