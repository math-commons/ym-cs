import ResetPrice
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


variable {u v a : ℝ}

variable {D₀ R δ J : ℝ} {h : 0 < r} {ha : 0 < a} {G : Dens (fine l M)}
  {F : Dens M}

open Propagation.Assembly


def actionAt (F : Dens M) (t β : ℝ) (V : Field M) :=
  (YMCS.SeriesGradient.total F (divide t (Vacuum.coord V))).re * (t^2) * β

lemma divide_field (p : 0 < t) (u : AngleSlot M → ℝ) : divide t (atField t u) = u := by
  change t⁻¹ • t • u = u
  exact inv_smul_smul₀ p.ne' _

theorem action_paid (p : 0 < t) (e : 0 < β) (a : pays hr K F) :
    Paid hr (t^2*K) t β (actionAt F t β) := by
  refine ⟨fun i => (t^2) • projectReal (F i),?_,?_⟩
  · intro i
    rw [scaleCost,abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left ((project_price _ _).trans (a _)) (sq_nonneg t)
  intro u hu
  rw [normalizedAction,actionAt,inverse_coords,divide_field p,mul_div_cancel_right₀ _ e.ne',
    YMCS.SeriesGradient.total,YMCS.SeriesGradient.total,Complex.re_sum,sum_mul,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq _ _ hu,map_smul,project_read _ _ hu,Complex.real_smul,
    Complex.ofReal_mul,mul_comm]

theorem action_agrees {A₀ : Field M → ℝ} (p : 0 < t) (e : 0 < β)
    (a : Describes t β A₀ F) : actionAt F t β =ᶠ[𝓝 1] A₀ := by
  have x := (divide_regular t (0:Space M)).continuousAt.tendsto
  have z : divide t (0:Space M) = 0 := by ext; simp [divide,unpack]
  rw [z] at x
  filter_upwards [(x.comp cont_coord).eventually a,recover_near] with V j m
  change YMCS.SeriesGradient.total F (divide t (Vacuum.coord V)) =
    (normalized t (normalizedAction β A₀) (divide t (Vacuum.coord V)):ℂ) at j
  rw [actionAt,j,Complex.ofReal_re,Propagation.normalized,at_divide p,m,normalizedAction]
  field_simp

theorem weaker_paid {P : Field M → ℝ} {hs : 0 ≤ u} (e : u ≤ r)
    (n : K ≤ D) (f : Paid hr K y β P) : Paid hs D y β P := by
  obtain ⟨L,k,j⟩ := f
  exact ⟨L,fun i => (VacuumDensity.decrease hr hs e k i).trans n,j⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
