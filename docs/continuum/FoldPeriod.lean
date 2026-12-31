import ScaleJacobian
/-!
# Split a momentum period between its two sine zeros
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

open Set (Ioc Icc)
def arc (a b : ℝ) := (MeasureTheory.volume : Measure ℝ).restrict (Ioc a b)
def half := arc (-(π/2)) (π/2)
def full := arc (-π) π
def fold : Bool → ℝ → ℝ
  | false, x => x
  | true, x => if x ≤ 0 then x + π else x + (-π)

lemma fold_meas (b : Bool) : Measurable (fold b) := by
  cases b
  · exact measurable_id
  · exact Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.add_const _)

lemma translate (a b c : ℝ) :
    (arc a b).map (· + c) = arc (a+c) (b+c) := by
  have h := Measure.restrict_map (μ:=(MeasureTheory.volume : Measure ℝ))
    (measurable_id.add_const c) (s:=Ioc (a+c) (b+c)) measurableSet_Ioc
  have e : (fun x => x+c) ⁻¹' Ioc (a+c) (b+c) = Ioc a b := by ext x; simp
  change ((MeasureTheory.volume : Measure ℝ).map (· + c)).restrict _ =
    (MeasureTheory.volume.restrict ((fun x => x+c) ⁻¹' Ioc (a+c) (b+c))).map (· + c) at h
  rw [e,Measure.IsAddRightInvariant.map_add_right_eq_self] at h
  exact h.symm

lemma split_arc {a b c : ℝ} (h : a ≤ b) (g : b ≤ c) :
    arc a c = arc a b + arc b c := by
  unfold arc
  rw [← Set.Ioc_union_Ioc_eq_Ioc h g]
  exact Measure.restrict_union (Set.disjoint_left.mpr fun _ u v => v.1.not_ge u.2) measurableSet_Ioc

lemma split_period : full = ∑ b : Bool, half.map (fold b) := by
  have p := pi_pos
  have a : (arc (-(π/2)) 0).map (fold true) = arc (π/2) π := by
    trans (arc (-(π/2)) 0).map (· + π)
    · apply Measure.map_congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact if_pos hx.2
    rw [translate,zero_add,show -(π/2)+π=π/2 by ring]
  have b : (arc 0 (π/2)).map (fold true) = arc (-π) (-(π/2)) := by
    trans (arc 0 (π/2)).map (· + (-π))
    · apply Measure.map_congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact if_neg (not_le.mpr hx.1)
    rw [translate,zero_add,show π/2+-π=-(π/2) by ring]
  have j : half.map (fold true) = arc (π/2) π + arc (-π) (-(π/2)) := by
    rw [half,split_arc (b:=0) (by linarith) (by linarith), Measure.map_add _ _ (fold_meas _),a,b]
  have k : half.map (fold false) = half := Measure.map_id
  rw [Fintype.sum_bool,j,k,full,half,split_arc (b:=-(π/2)) (by linarith) (by linarith),
    split_arc (a:=-(π/2)) (b:=π/2) (by linarith) (by linarith)]
  ac_rfl

#print axioms split_period

end YMCS.Terminal.Band.Scale
end
