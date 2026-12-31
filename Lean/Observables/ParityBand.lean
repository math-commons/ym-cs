import JetWindow
import ParityLinearTest
/-!
# Finite-band comparison at level one

With the controls fixed, one band can be used for all lattice spacings
and all sufficiently short separations. Its width is independent of
the total number of blocking steps.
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

variable {R a : ℝ}

theorem band_error (ha : 0 ≤ a) (hg : 0 < g) (hR : 0 ≤ R) (h : CloverRun m j hL p g)
    (v : h.Charts) (b : h.Projections v R) :
      |scaled m j g hL - h.localLinear v b a / distance L (fraction m)| ≤
        oddRemainder p R g (distance L (fraction m)) + History.outer p R*a*(g/4) := by
  have hd := (geom m hL).distance_pos
  have hz : 0 < running (L:=L) m g := mul_pos hd (by positivity)
  have est := h.window_error v b hz hR ha
  rw [initial_value m j hL hg] at est
  rw [show scaled m j g hL - h.localLinear v b a / distance L (fraction m) =
    (distance L (fraction m) * scaled m j g hL - h.localLinear v b a) /
      distance L (fraction m) by rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact est.trans_eq (by unfold running oddRemainder; ring)



def BandTest (p : Controls) (R a g : ℝ) :=
  ∃ h : CloverRun m j hL p g, ∃ v : h.Charts, ∃ b : h.Projections v R,
    h.localLinear v b a ≤ distance L (fraction m) * (model m g j + reserve g)

theorem band_margin (hg : 0 < g) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (quiet : History.outer p R*a*(g/4) ≤ reserve g / 4)
    (short : oddRemainder p R g (distance L (fraction m)) ≤ reserve g / 4)
    (test : ∃ᶠ j in atTop, BandTest m j hL p R a g) :
    distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im ≤ -(reserve g / 2) := by
  refine le_of_tendsto_of_frequently (scaled_limit m hg hL) (test.mono ?_)
  rintro j ⟨h,v,b,c⟩
  have q := (div_le_iff₀' (geom m hL).distance_pos).mpr c
  have f := (abs_le.mp (band_error m j hL ha hg hR h v b)).2
  linarith only [q,model_bound m hg j,f,quiet,short]

theorem band_signal (hg : 0 < g) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (quiet : History.outer p R*a*(g/4) ≤ reserve g / 4)
    (test : ∃ᶠ m : ℕ+ in atTop, ∃ᶠ j in atTop, BandTest m j hL p R a g) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < ε ∧ Signal hg h := by
  have d := sep_limit L
  have u : Tendsto (fun m => oddRemainder p R g (distance L (fraction m))) atTop (𝓝 0) := by
    simpa only [oddRemainder,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (d.const_mul (History.oddPrice p R * (g/4)^2)).add ((d.pow 2).const_mul (p.rough*(g/4)^3))
  intro ε hε
  have z := reserve_pos hg
  obtain ⟨m,ok,s,t⟩ := (test.and_eventually ((d.eventually (gt_mem_nhds hε)).and
    (u.eventually (ge_mem_nhds (by positivity : 0 < reserve g / 4))))).exists
  refine ⟨fraction m,geom m hL,s,signal_of_negative hg _ ?_⟩
  exact neg_of_mul_neg_right ((band_margin m hL hg hR ha quiet t ok).trans_lt
    (neg_neg_of_pos (half_pos z))) (pow_pos (geom m hL).distance_pos 5).le

#print axioms band_error
#print axioms band_signal
end YMCS.Torus.ParityClover.Grid
end
