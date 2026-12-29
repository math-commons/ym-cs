import SmallScore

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


def energy (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (fine l M) → ℝ)
    (p : Space M × Space2 l M) := l.val/β * testCost l M β τ A p

include old
lemma regular_energy : ContDiffAt ℝ ω (energy l M β τ A) 0 :=
  contDiffAt_const.mul (regular_test (data old).2.2.1)

theorem zero_score : ∀ᶠ a in 𝓝 0, score (energy l M β τ A) (a,selected B a) = 0 := by
  have q := (tendsto_id (x := 𝓝 (0:Space M))).prodMk_nhds (selected_limit B)
  have p := (Schur.history (tower_properties (data old).2.1).1).1
  filter_upwards [q.eventually (competitors B),selected_value B] with a h g
  have k : IsLocalMin (fun v => energy l M β τ A (a,v)) (selected B a) := by
    refine h.mono fun v hv => mul_le_mul_of_nonneg_left (g.le.trans hv) (by positivity)
  exact k.fderiv_eq_zero

theorem chart_second :
    YMCS.HighForm.Second (fun x => energy l M β τ A (0,x)) H.op := by
  intro x
  obtain ⟨_,r,_,_⟩ := data old
  obtain ⟨_,_,e,d⟩ := tower_properties r
  have y := filled_jet (g := fun t : ℝ => t • x) (zero_smul _ x) (ray_linear x)
  have f := (joint_limit d τ y (const_jet M)).const_mul (l.val/β)
  rw [normalized_vacuum old H]
  refine f.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [energy]
  rw [show testCost l M β τ A (0,0) = 0 from test_zero e]
  simp only [testCost,lift_zero]
  ring

include B in
theorem chart_hessian (x : Space2 l M) :
    hessian (energy l M β τ A) 0 x = H.op x := by
  have z := (zero_score B old).self_of_nhds
  rw [selected_zero] at z
  have a := regular_energy old
  exact HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
    H.symm (symmetric a) (chart_second old H) (second a z) (Eventually.of_forall fun _ => rfl) x


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
