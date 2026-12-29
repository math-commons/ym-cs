import PositiveQuadratic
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


theorem linear_error {I : Type} {w : I → ℝ} {F : Series I} {f : ℝ → ℂ} {D : ℂ}
    (p : ∀ i, |w i| ≤ 1) (d : HasDerivAt f D 0) (o : f 0 = 0)
    (a : ∀ᶠ x in 𝓝 0, ray w F x = f x)
    {t : ℝ} (b : |t| ≤ 1) : ‖ray w F t - (t:ℂ)*D‖ ≤ t^2*‖F‖ := by
  have p₀ : ray w F 0 = 0 := a.self_of_nhds.trans o
  let E := ray w (degreePart 1 F) 1
  have e (t : ℝ) (b : |t| ≤ 1) :
      ray w F t - (t:ℂ)*E = ray w (fromDegree 2 F) t := by
    rw [beginning w p F b,split_ray w p F 1 b,part_ray,pow_one,p₀,zero_add,add_sub_cancel_left]
  have g : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have j : Tendsto (fun x : ℝ => ray w (fromDegree 2 F) x / (x:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => |x| * ‖F‖) ?_ (by simpa using g.abs.mul_const ‖F‖)
    filter_upwards [g.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
      with x hx hx₀
    have ne : x ≠ 0 := hx₀
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    exact (ray_bound w p F 2 (x := x) hx.le).trans_eq (by ring)
  have z : HasDerivAt f E 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have j₁ := j.const_add E
    rw [add_zero] at j₁
    exact by
      refine j₁.congr' ?_
      filter_upwards [g.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),
        self_mem_nhdsWithin,g.eventually a] with x hx h₀ hu
      have ne : x ≠ 0 := h₀
      change ray w F x = f x at hu
      rw [zero_add,o,sub_zero,← hu,← e x hx.le,Complex.real_smul,Complex.ofReal_inv]
      have ne' : (x:ℂ) ≠ 0 := by exact_mod_cast ne
      rw [sub_div,mul_div_cancel_left₀ _ ne']
      ring
  rw [d.unique z,e t b]
  simpa only [sq_abs] using ray_bound w p F 2 b

end
end YMCS.Torus.Vacuum.Slice.Continuation
