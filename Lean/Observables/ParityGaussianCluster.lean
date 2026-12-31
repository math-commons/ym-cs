import JetExpansion
import ParityClusterMargin
/-!
# Approximation of the level-one imaginary part by Gaussian integrals

Any admissible choice of joint Taylor rows suffices. The estimate can be
used with a single witness for the retained Gaussian comparison.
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

variable {p : Controls}

theorem interaction_error (hg : 0 < g) (h : CloverRun m j hL p g) (v : h.Charts) :
      |scaled m j g hL - (h.principal v + h.response v).im / distance L (fraction m)| ≤
        highPrice p g (distance L (fraction m)) := by
  have hd := (geom m hL).distance_pos
  have hz : 0 < running (L:=L) m g := mul_pos hd (by positivity)
  obtain ⟨_,_,b⟩ := h.comparison v hz
  have a := (Complex.abs_im_le_norm _).trans b
  rw [Complex.sub_im,initial_value m j hL hg] at a
  rw [show scaled m j g hL - (h.principal v + h.response v).im / distance L (fraction m) =
    (distance L (fraction m) * scaled m j g hL - (h.principal v + h.response v).im) /
      distance L (fraction m) by rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact a.trans_eq (by unfold running highPrice; ring)


theorem gaussian_margin (hg : 0 < g) (h : CloverRun m j hL p g)
    (v : h.Charts)
    (t : (h.principal v + h.response v).im ≤ distance L (fraction m) *
      (model m g j + reserve g)) :
    scaled m j g hL ≤ -reserve g + highPrice p g (distance L (fraction m)) := by
  have b := interaction_error m j hL hg h v
  have l := (div_le_iff₀' (geom m hL).distance_pos).mpr t
  linarith only [l,model_bound m hg j,(abs_le.mp b).2]

theorem gaussian_signal (hg : 0 < g) (p : Controls)
    (low : ∃ᶠ m : ℕ+ in atTop, ∃ᶠ j in atTop, ∃ h : CloverRun m j hL p g,
      ∃ v : h.Charts, (h.principal v + h.response v).im ≤
        distance L (fraction m) * (model m g j + reserve g)) :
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
  rintro j ⟨h,v,b⟩
  linarith only [gaussian_margin m j hL hg h v b,t]

#print axioms interaction_error
#print axioms gaussian_margin
#print axioms gaussian_signal
end YMCS.Torus.ParityClover.Grid
end
