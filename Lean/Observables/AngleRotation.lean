import AngleTangent

/-!
# The derivative and orbit of the unscaled angle map
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}

def out (B : Branch l M β τ F) (P : Potential l M) (u : Row M) (j : AngleSlot (fine l M)) :=
  turn (args B P j.1 u) j.2

lemma out_zero (B : Branch l M β τ F) (P : Potential l M) :
    out B P 0 = 0 := by
  funext j
  rw [out,args_zero,turn_zero]
  rfl

theorem out_ray (s : Solved τ (fine l M) β C F) (ht : 0 < τ)
    (q : Representative B P S μ c) (u : Row M) :
    HasDerivAt (fun x : ℝ => out B P (x • u))
      (fun j => MatrixData.pairing (S j.1 j.2) u) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  have e : HasFDerivAt turn (fderiv ℝ turn 0) (args B P j.1 ((0:ℝ) • u)) := by
    rw [zero_smul,args_zero]
    exact (turn_regular.differentiableAt (by simp)).hasFDerivAt
  have d := HasFDerivAt.comp_hasDerivAt (l:=turn) (l':=fderiv ℝ turn 0) 0 e
    (triple_ray s ht B P j.1 u)
  rw [turn_slope] at d
  rw [q.identity]
  exact hasDerivAt_pi.mp d j.2

lemma args_limit (B : Branch l M β τ F) (P : Potential l M) (e : Edge l M) :
    Tendsto (args B P e) (𝓝 0) (𝓝 0) := by
  have d : Tendsto (fill (l:=l) (M:=M)) (𝓝 0) (𝓝 0) := by
    simpa only [fill_zero] using (regular_fill (l:=l) (M:=M) 0).continuousAt.tendsto
  have h (v : Row M) : Tendsto (MatrixData.pairing v) (𝓝 0) (𝓝 0) := by
    have t : Continuous (MatrixData.pairing v) := by unfold MatrixData.pairing; fun_prop
    simpa [MatrixData.pairing] using t.tendsto 0
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [args,triple,level]
  by_cases a : j.1 = 0
  · simp only [if_pos a]; exact h _
  simp only [if_neg a]
  by_cases b : j.1 = 1
  · simp only [if_pos b]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (d.comp ((selected_limit B).comp feed_limit)) e) j.2
  simp only [if_neg b]
  exact h _

lemma exp_feed (M : Shape) : ∀ᶠ u in 𝓝 (0 : Row M),
    lift (feed u) = linksOf (assemble M u) := by
  have d : Tendsto (assemble M) (𝓝 0) (𝓝 0) := by simpa using (assemble M).continuous.tendsto 0
  have h : ∀ᶠ u in 𝓝 (0 : Row M), ∀ e, Vacuum.curve
      (Angular.get (Angular.put (assemble M u e))) 1 = Angular.put (assemble M u e) :=
    eventually_all.mpr fun e => (Angular.put_limit.comp (tendsto_pi_nhds.mp d e)).eventually Angular.back
  filter_upwards [h] with u hu
  exact funext hu

#print axioms out_zero
#print axioms out_ray
#print axioms args_limit
#print axioms exp_feed

end YMCS.Descent.Chart
