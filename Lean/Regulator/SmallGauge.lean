import GaugeNormalize
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real

/-- Quantitative small gauge on every rectangular three-torus.
No assumptions on winding, Polyakov loops, or divisibility. -/
theorem small_gauge :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ h : ℕ, 0 < h → ∀ M : Shape, Tall (8*h) M →
        ∀ r : ℝ, (h:ℝ)^2 * √(2*r) ≤ η → SmallFrames (C/h) r M := by
  obtain ⟨δ,s,d,_,e,a⟩ := blend (le_refl 4)
  let η := s/(132:ℝ)^2
  let C := (8*(66*η + 1) + 1)/δ
  have y : 0 < η := by unfold η; positivity
  refine ⟨η,C,y,by unfold C; positivity,?_⟩
  intro h p M u r f
  have l : 0 < (h:ℝ) := by exact_mod_cast p
  apply Grid.gauge (P := ⟨p,u⟩) d a
  · unfold η at f
    linarith only [(le_div_iff₀ (by norm_num : (0:ℝ)<132^2)).mp f]
  · rw [← mul_div_assoc,show δ*C = 8*(66*η+1)+1 from
      mul_div_cancel₀ _ d.ne',lt_div_iff₀ l]
    have w : (1/(h:ℝ))*h = 1 := div_mul_cancel₀ _ l.ne'
    linarith only [w,f]

/-- The global gauge hypothesis of the forward rectangle is a
consequence of the compact-link Wilson defect bound. -/
theorem input : GaugeInput := by
  obtain ⟨η,C,e,c,q⟩ := small_gauge
  intro s a
  obtain ⟨h,t⟩ := exists_nat_gt (C/s)
  have l : 0 < (h:ℝ) := (div_pos c a).trans t
  have p : 0 < h := by exact_mod_cast l
  have u : C/h ≤ s := (div_le_iff₀ l).mpr (by linarith only [(div_lt_iff₀ a).mp t])
  let b := η/(h:ℝ)^2
  have g : 0 < b := by unfold b; positivity
  refine ⟨8*h,b^2/2,by positivity,fun M v V w => ?_⟩
  have j : (h:ℝ)^2 * √(2*(b^2/2)) ≤ η := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq g.le]
    exact (mul_div_cancel₀ _ (by positivity : (h:ℝ)^2 ≠ 0)).le
  obtain ⟨o,d⟩ := q h p M v _ j V w
  exact ⟨o,small_mono d u⟩

end
end YMCS.Torus.GaugeCover
