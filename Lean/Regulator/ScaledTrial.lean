import ActualTrial

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (s : 0 < ρ) (e : ρ ≤ 1) (L : Lift l M)


lemma argument_scale (t : ℝ) :
    argument (t • u) (t • x) = t • argument u x := by
  funext i
  rcases i with i|i
  · rfl
  exact congrFun (smul_comm (1/2:ℝ) t u) i

include s e
lemma radial_real {I : Type} (F : Series I) (v : I → ℝ) (a : Box v) (c : ℝ) :
    evaluateReal (c • dilate ρ F) v = c • evaluateReal F (ρ • v) := by
  have h := Degrees.inside v a (x := ρ) (by rwa [abs_of_pos s])
  rw [eval_eq _ _ a,map_smul,dilate_read s.le e,on_ray v _ _ h,eval_eq F _ h]

theorem low_scale (hu : Box u) (hx : Box x) :
    lowAt (adjusted P L ρ) u x = (ρ^2)⁻¹ • lowAt P (ρ • u) (ρ • x) := by
  simp only [lowAt,adjusted,cutoff_smul,cutoff_dilate s e,SeriesGradient.total,energyAt,
    argument_scale]
  simp only [radial_real s e _ u hu,radial_real s e _ x hx,radial_real s e _ _ (box_arg u x hu hx),
    smul_add,smul_sum]

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
