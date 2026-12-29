import TurnTriangle
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open YMCS.Ward.Link
namespace Triangle

theorem reduce {L : ℝ} (p : 1 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ {a : ℝ}, 0 ≤ a → a ≤ r → ∀ x y z : Vec,
    ‖x‖ ≤ L*a → ‖z‖ ≤ L*a → ‖x+y-z‖ ≤ a/4 →
    curve (chart (x,y,z)) 1 = link (x,y,z) ∧ ‖chart (x,y,z)‖ ≤ a/2 := by
  have d := (regular.differentiableAt (by simp)).hasFDerivAt
  rw [zero,hasFDerivAt_iff_isLittleO_nhds_zero] at d
  have o : error 0 = 0 := zero_mid 0
  have u : 0 < L := by linarith
  have j : ∀ᶠ v in 𝓝 (0:Triple), ‖error v‖ ≤ 1/(12*L)*‖v‖ := by
    simpa only [zero_add,o,sub_zero,_root_.zero_apply] using
      d.def (show 0 < 1/(12*L) by positivity)
  have k : FieldAt (M := fun _ => 1) (fun a _ => link a) 0 := fun _ => regular_link
  obtain ⟨r,e,f⟩ := Metric.mem_nhds_iff.mp (j.and (k.back (funext fun _ => unit)))
  refine ⟨r/(4*L),by positivity,?_⟩
  intro a n s x y z h t b
  rw [le_div_iff₀ (by positivity)] at s
  have l : a ≤ L*a := le_mul_of_one_le_left n p
  have w : ‖y‖ ≤ 3*L*a := by
    calc
      ‖y‖ = ‖(x+y-z) + z - x‖ := by abel_nf
      _ ≤ ‖x+y-z‖ + ‖z‖ + ‖x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by linarith
  have g : ‖((x,y,z):Triple)‖ ≤ 3*L*a := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le (by linarith) (max_le w (by linarith))
  obtain ⟨d₀,d₁⟩ := f (Metric.mem_ball.mpr (by
    rw [dist_zero_right]; exact g.trans_lt (by linarith)))
  have v : ‖error (x,y,z)‖ ≤ a/4 :=
    d₀.trans ((mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by field_simp; ring))
  refine ⟨congrFun d₁ (0,0),?_⟩
  exact (norm_le_norm_sub_add (chart (x,y,z)) (x+y-z)).trans
    ((add_le_add v b).trans_eq (by ring))

end Triangle

end
end YMCS.Torus.Vacuum.Slice.Continuation
