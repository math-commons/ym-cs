import JetLinear
import JetCauchy
import JetProducts
import LinkCost
/-! Bound probe jets after substituting a real germ into a convergent
series in arbitrarily many letters. The fixed ball belongs to the series,
not to the substituted germ. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}

variable {J : Type} [Fintype J] {u : Vars M → J → ℝ}

def embed (J : Type) [Fintype J] : (J → ℝ) →L[ℝ] (J → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

lemma complex_input (a : Jets d unit u U) : Jets d unit (embed J ∘ u) U := by
  have q (x : J → ℝ) : ‖embed J x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change ‖(↑(x i) : ℂ)‖ ≤ ‖x‖
    rw [Complex.norm_real]
    exact norm_le_pi_norm _ _
  simpa using a.map (embed J) q zero_le_one

lemma jet_series (T : Series J) (a : Jets d unit u U) (z : u 0 = 0) :
    Jets d unit (evaluateReal T ∘ u) (chainPrice U * ‖T‖) := by
  have s : AnalyticOnNhd ℂ (Hol.eval T) (ball 0 1) := fun _ h =>
    Hol.regular T (mem_ball_zero_iff.mp h)
  have t : ∀ y ∈ ball 0 1, ‖Hol.eval T y‖ ≤ ‖T‖ := fun _ h =>
    hol_price T (mem_ball_zero_iff.mp h)
  have p : (0:J → ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨k,m⟩ := cauchy_two s t
  have h := (complex_input a).compose (by simp [z])
    ((s 0 p).contDiffAt.restrict_scalars ℝ) (t _ p) k m
  refine h.congr ?_
  filter_upwards [a.reg.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖u 0‖ < 1 from by simp [z]))] with x hx
  change evaluateReal T (u x) = Hol.eval T (fun i => ↑(u x i))
  rw [Hol.agrees T _ (lift_point hx),eval_eq _ _ (lift_point hx)]

lemma priced_series (T : Series J) (a : Jets d unit u U) (z : u 0 = 0)
    (q : ℂ) (c : ‖T‖ ≤ V) :
    Jets d unit (fun x => q * evaluateReal T (u x)) (‖q‖ * (chainPrice U * V)) := by
  let L := q • ContinuousLinearMap.id ℝ ℂ
  have h := a.nonneg
  have e : 0 ≤ chainPrice U := by unfold chainPrice; positivity
  have f := (jet_series T a z).mono (mul_le_mul_of_nonneg_left c e)
  exact f.map L (fun w => (norm_mul_le q w)) (norm_nonneg q)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
