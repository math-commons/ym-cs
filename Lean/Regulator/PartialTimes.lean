import CostVariation
/-! Read marked partials in their actual order. Each marking rescales
the remaining arguments by four. -/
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

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {J Y : Type} [Fintype J] (T : Series J)

def spike (i : J) : J → ℝ := Pi.single i 1

def markedAt (T : Series J) (v : Fin p → J) :=
  iteratedFDeriv ℝ p (evaluateReal T) 0 (fun i => spike (v i))

lemma zero_regular : ContDiffAt ℝ ω (evaluateReal T) 0 :=
  analytic_eval T (by simp)

lemma marked_zero (v : Fin 0 → J) : ‖markedAt T v‖ ≤ ‖T‖ := by
  change ‖evaluateReal T 0‖ ≤ _
  exact hol_price T (z := fun j => ↑((0 : J → ℝ) j)) (by
    rw [pi_norm_lt_iff (by norm_num)]
    simp)

theorem marked_next (v : Fin (p+1) → J) :
    markedAt T v = (4:ℝ)^p • markedAt (partialRow T (v (Fin.last p))) (Fin.init v) := by
  let j := v (Fin.last p)
  let G := partialRow T j
  let L : (J → ℝ) →L[ℝ] (J → ℝ) := (4:ℝ) • ContinuousLinearMap.id ℝ _
  let R := ContinuousLinearMap.apply ℝ ℂ (spike j)
  have a : R ∘ D₁ (evaluateReal T) =ᶠ[𝓝 0] evaluateReal G ∘ L := by
    filter_upwards [Metric.ball_mem_nhds (0:J → ℝ) (show 0 < (1:ℝ)/4 by norm_num)]
      with z h
    exact read_partial T (mem_ball_zero_iff.mp h) j
  let w := fun i => spike (Fin.init v i)
  have g := DFunLike.congr_fun (a.iteratedFDeriv ℝ p).self_of_nhds w
  rw [R.iteratedFDeriv_comp_left ((reg (zero_regular T)).of_le
    (by simp : (p : WithTop ℕ∞) ≤ ω)) le_rfl,
    Mixed.right ((zero_regular G).of_le (by simp))] at g
  rw [markedAt,iteratedFDeriv_succ_apply_right]
  refine g.trans ?_
  change iteratedFDeriv ℝ p (evaluateReal G) 0 (fun i => (4:ℝ) • w i) =
    (4:ℝ)^p • iteratedFDeriv ℝ p (evaluateReal G) 0 w
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => (4:ℝ)) w,prod_const,
    card_univ,Fintype.card_fin]

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
