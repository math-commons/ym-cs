import UniformEnergy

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

open Angular
variable {ρ b : ℝ}


def link (a : Axis → ℝ) := curve a 1
def parameter (ρ : ℝ) (v : Axis → ℝ) (k : Axis) := angle (link v) k / ρ

lemma link_regular : LinkAt link 0 ∧ link 0 = 1 ∧ Tendsto link (𝓝 0) (𝓝 1) := by
  let N : Shape := fun _ => 1
  let X := fun v : Axis → ℝ => fun _ : Site N × Axis => v
  have q : ContDiffAt ℝ ω X 0 := contDiffAt_pi.mpr (fun _ => contDiffAt_id)
  have p : Tendsto X (𝓝 0) (𝓝 0) := q.continuousAt.tendsto
  exact ⟨at_lift q (0,0),congrFun (lift_zero (M := N)) (0,0),
    tendsto_pi_nhds.mp (lifting.comp p) (0,0)⟩

lemma parameter_cube (ρ : ℝ) (k : Axis) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ T : Series Axis, ‖T‖ ≤ 1 ∧
      YMCS.LocalTaylor.Realizes (fun v => (parameter ρ v k:ℂ)) b T := by
  have a := analytic_angle link_regular.1 link_regular.2.1
  have h : ContDiffAt ℝ ω (fun v => (parameter ρ v k:ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_pi.mp a k).div_const ρ)
  have z : (parameter ρ 0 k:ℂ) = 0 := by simp [parameter,link_regular.2.1,angle_one]
  obtain ⟨R,p,f⟩ := YMCS.LocalTaylor.small_cube h z zero_lt_one
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),self_mem_nhdsWithin]
    with b hb x using f b (le_of_lt x) hb.le

structure Recipe (ρ b : ℝ) (T : Axis → Series Axis) : Prop where
  costs : ∀ k, ‖T k‖ ≤ 1
  reads : ∀ v h k, evaluate (unitPoint v h) (T k) = (parameter ρ (b • v) k:ℂ)
  recovers : ∀ v : Axis → ℝ, (∀ k, |v k| ≤ 1) → put (ρ • parameter ρ (b • v)) = link (b • v)

theorem recipe (h : 0 < ρ) : ∃ b, 0 < b ∧ ∃ T, Recipe ρ b T := by
  obtain ⟨ε,p,d⟩ := Metric.eventually_nhds_iff.mp (link_regular.2.2.eventually angle_put)
  have g : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b ∧ b < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
      with b hb t using ⟨hb,t⟩
  obtain ⟨b,⟨a,e⟩,f⟩ := (g.and (eventually_all.mpr (parameter_cube ρ))).exists
  choose T c t using f
  have u : 0 < b := a
  refine ⟨b,u,T,c,fun v hv k => t k v hv,?_⟩
  intro v hv
  have z : ρ • parameter ρ (b • v) = angle (link (b • v)) := by
    funext i; rw [Pi.smul_apply,smul_eq_mul,parameter,mul_div_cancel₀ _ h.ne']
  rw [z]
  apply d
  have n : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simpa using hv i)
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos u]
  exact lt_of_le_of_lt (mul_le_of_le_one_right u.le n) e


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
