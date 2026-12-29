import ScoreQuadratic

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

variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1))


def grad (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (fine l M) → ℝ)
    (p : Space M × Space2 l M) := (InnerProductSpace.toDual ℝ (Space2 l M)).symm
      (score (energy l M β τ A) p)

include old
lemma grad_smooth : ContDiffAt ℝ ω (grad l M β τ A) 0 :=
  (InnerProductSpace.toDual ℝ (Space2 l M)).symm.contDiff.contDiffAt.comp _
    (regular_score (regular_energy old))

lemma grad_vanish :
    (fun a => grad l M β τ A (a,selected B a)) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [zero_score B old] with a h
  rw [grad,h,map_zero]

include B in
lemma grad_vertical (x : Space2 l M) :
    fderiv ℝ (grad l M β τ A) 0 (0,x) = H.op x := by
  have d := ((regular_score (regular_energy old)).differentiableAt (by simp)).hasFDerivAt
  have h := ((InnerProductSpace.toDual ℝ (Space2 l M)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp 0 d
  rw [← chart_hessian B old H]
  exact DFunLike.congr_fun h.fderiv (0,x)

include ht in
lemma grad_derivative (a : Space M) (x : Space2 l M) :
    fderiv ℝ (grad l M β τ A) 0 (a,x) = H.op (x - response B a) := by
  obtain ⟨o,r,h,_⟩ := data old
  have d := ((stationary_branch B r o ht h).1.differentiableAt (by simp)).hasFDerivAt
  have g : DifferentiableAt ℝ (grad l M β τ A) ((0:Space M),selected B 0) := by
    rw [selected_zero]
    exact (grad_smooth old).differentiableAt (by simp)
  have v := (g.hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) _).prodMk d)).fderiv
  change fderiv ℝ (fun b => grad l M β τ A (b,selected B b)) 0 = _ at v
  rw [(grad_vanish B old).fderiv_eq,fderiv_const_apply] at v
  have e := DFunLike.congr_fun v.symm a
  change fderiv ℝ (grad l M β τ A) (0,selected B 0) (a,response B a) = 0 at e
  rw [selected_zero] at e
  change fderiv ℝ (grad l M β τ A) 0 (a,response B a) = 0 at e
  rw [← grad_vertical B old H,
    show ((0:Space M),x-response B a) = (a,x) - (a,response B a) by simp [Prod.mk_sub_mk],
    map_sub,e,sub_zero]


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
