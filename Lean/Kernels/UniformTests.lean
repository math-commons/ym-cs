import UniformThree
import HistoryIteration

/-! The common-chart test and both retained positive link-ball
estimates for the actual compact regulator. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation Continuation.Combined Combined.Axial

theorem uniform_tests {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      ∀ level : ℤ, TestedIteration l τ level := by
  obtain ⟨L₁,step⟩ := uniform_iteration ht
  obtain ⟨μ,D,hm,hd,faces⟩ := four_G ht
  obtain ⟨_,L₂,_,apply⟩ := triple_inputs ht hd.le
  obtain ⟨γ,Z,p,z,g⟩ := Assembly.Smoothing.MatrixData.Axial.uniform_links ht hd.le
  refine ⟨max L₁ (max L₂ (8*Z)),?_⟩
  intro l o hl e
  obtain ⟨a,b⟩ := max_lt_iff.mp e
  obtain ⟨b₀,w⟩ := max_lt_iff.mp b
  have u : 2 ≤ l.val := by omega
  have r := lt_min p hm
  have sm : Smooth l τ (min γ μ) (Z/l.val) := g u r (min_le_left _ _)
    (Assembly.Criterion.face_cut (min_le_right _ _) (faces l o hl))
  have s : Z/l.val ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨_,_,c,q,_⟩ := step l o hl a
  exact tested_iteration u ht (apply l b₀ ⟨μ,hm,faces l o hl⟩ c q)
    ⟨_,_,r.le,by positivity,s,sm⟩

end YMCS.Descent
