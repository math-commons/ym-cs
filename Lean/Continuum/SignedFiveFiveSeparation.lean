import SignedFiveFiveScreen
/-! Conditional spectral consequences, allowing a ground band of rank greater than one. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
theorem accepted_one (a : Reliable k R) (h : 0 < s) (p : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 ≤ θ) (b₀ : θ < 1)
    (f : passesFive (sequenceBox k R o θ s) (1/51200) (5/4)) (b : ℝ) :
    let F := Five.box (Torus.ObservationGrid.slide P b) s
    LimitRank.Result F 1 ∧ ∀ n : ℕ, ∀ i ∈ Set.Icc ((2:ℝ)^n) (2^n*3),
      ∀ j ∈ Set.Icc ((2:ℝ)^n) (2^n*3), window F i j (2^n) Five.Exterior.rate := by
  obtain ⟨e,g⟩ := (passes_iff a h p w t₀ b₀ _ _).mp f
  exact ⟨LimitRank.sharp_result one_pos p h e g b,fun n _ x₀ _ y₀ =>
    rank_one (Five.actual_trace one_pos p h b) (five_window one_pos p h e g b) n x₀ y₀⟩

theorem accepted_band (a : Reliable k R) (h : 0 < s) (p : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 ≤ θ) (b₀ : θ < 1)
    (j : 0 < r) (l : 128*u*((r:ℝ)+1) ≤ 1) (d : 0 < v) (q₀ : ready r v (3440*u))
    (f : passesFive (sequenceBox k R o θ s) u ((r:ℝ)+1/4)) (b : ℝ) :
    LimitRank.Result (Five.box (Torus.ObservationGrid.slide P b) s) r := by
  obtain ⟨e,g⟩ := (passes_iff a h p w t₀ b₀ _ _).mp f
  refine LimitRank.five_result one_pos p h j ⟨?_,g⟩ d (ready_mono q₀ (by linarith)) b
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num))
    (by positivity)).trans l

end YMCS.Marked.Shell.LocalPhase
end
