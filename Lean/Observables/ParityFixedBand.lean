import ParityBand
/-!
# A common finite set of relevant scales can be chosen in advance

The controls are fixed first. The comparison concerns only the
terms in the band. Outside the band no sign information is needed.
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


theorem fixed_band (hg : 0 < g) (p : Controls) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ N : ℕ,
      (∀ (m : ℕ+) (j : ℕ) (h : CloverRun m j hL p g), (h.window a).card ≤ N) ∧
      ((∃ᶠ m : ℕ+ in atTop, ∃ᶠ j in atTop, BandTest m j hL p R a g) →
        ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < ε ∧ Signal hg h) := by
  have id₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t : Tendsto (fun a : ℝ => History.outer p R*a*(g/4)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (id₀.const_mul (History.outer p R)).mul_const (g/4)
  have pos := reserve_pos hg
  filter_upwards [self_mem_nhdsWithin,t.eventually
    (ge_mem_nhds (by positivity : 0 < reserve g / 4))] with a ha u
  change 0 < a at ha
  obtain ⟨N,w⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    ).atTop_mul_const (pow_pos ha 2) |>.eventually (eventually_gt_atTop (1:ℝ))).exists
  exact ⟨N,fun m j h => h.window_size ha N w,band_signal hL hg hR ha.le u⟩

#print axioms fixed_band
end YMCS.Torus.ParityClover.Grid
end
