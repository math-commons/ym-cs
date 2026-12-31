import ParityCluster
/-!
# Reduction to the retained low coefficients at level one

A fixed fraction of the Gaussian margin suffices. No condition is imposed
on the discarded coefficients or on their phase. The remaining comparison
only sees the joint source rows of the retained orders.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.Cluster
open Vacuum.Comparison
variable {L g : ℝ} (m : ℕ+) (j : ℕ) (hL : 0 < L)

def LowMargin {p : Controls} (g : ℝ) (h : CloverRun m j hL p g) :=
  ∀ H D : Fin (h.n+1) → ℕ → ℂ, (∀ i, (h.A i).Common (D i) (H i)) →
    (∑ i, (H i 6 + D i 8)).im ≤ distance L (fraction m) * (model m g j + reserve g)

variable {p : Controls}

theorem finite_margin (hg : 0 < g) (h : CloverRun m j hL p g)
    (t : LowMargin m j hL g h) :
    scaled m j g hL ≤ -reserve g + highPrice p g (distance L (fraction m)) := by
  obtain ⟨H,D,c,b⟩ := cluster_error m j hL hg h
  have l := (div_le_iff₀' (geom m hL).distance_pos).mpr (t H D c)
  linarith only [l,model_bound m hg j,(abs_le.mp b).2]

theorem cluster_signal (hg : 0 < g) (p : Controls)
    (low : ∃ᶠ m : ℕ+ in atTop, ∃ᶠ j in atTop, ∃ h : CloverRun m j hL p g,
      LowMargin m j hL g h) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < ε ∧ Signal hg h := by
  have f : Tendsto (fun m : ℕ+ => (m.val:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop.2 fun n =>
      (eventually_ge_atTop (⟨n+1,by omega⟩ : ℕ+)).mono fun m h =>
        le_trans (Nat.le_succ n) h
  have q : Tendsto fraction atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (f.const_mul_atTop (by norm_num : (0:ℝ) < 16))
  have d : Tendsto (fun m => distance L (fraction m)) atTop (𝓝 0) := by
    simpa only [distance,mul_zero,zero_mul] using (q.const_mul 2).mul_const L
  have tail : Tendsto (fun m => highPrice p g (distance L (fraction m))) atTop (𝓝 0) := by
    simpa only [highPrice,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (d.const_mul (p.high*(g/4)^2)).add ((d.pow 2).const_mul (p.rough*(g/4)^3))
  intro ε hε
  have pos := half_pos (reserve_pos hg)
  obtain ⟨m,ok,s,t⟩ := (low.and_eventually ((d.eventually (gt_mem_nhds hε)).and
    (tail.eventually (ge_mem_nhds pos)))).exists
  refine ⟨fraction m,geom m hL,s,(signal_iff m hg hL).mpr ⟨_,pos,ok.mono ?_⟩⟩
  rintro j ⟨h,b⟩
  linarith only [finite_margin m j hL hg h b,t]

#print axioms finite_margin
#print axioms cluster_signal
end YMCS.Torus.ParityClover.Grid
end
