import TrialJacobian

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


variable (p : 0 < ρ) (a : 0 < η) (hb : 0 < β)
    (model : TrialIdentity B P U ρ η) (linkage : LocalScore W P)



lemma inside :
    ∀ᶠ z : PairOfFields l M in 𝓝 0, ‖argument z.1 z.2‖ < 1/2 := by
  have t : Continuous (fun z : PairOfFields l M => argument z.1 z.2) := by
    apply continuous_pi
    rintro (i|j)
    · exact (continuous_apply i).comp continuous_snd
    exact continuous_const.mul ((continuous_apply j).comp continuous_fst)
  have a : argument (0 : AngleSlot M → ℝ) (0 : Slot l M → ℝ) = 0 := by
    funext i; cases i <;> simp [argument]
  refine (t.norm.tendsto _).eventually (gt_mem_nhds ?_)
  change ‖argument 0 (0 : Slot l M → ℝ)‖ < 1/2
  rw [a,norm_zero]; norm_num

def Matches (ρ η : ℝ) (N : Expansion l M) (Y : Displacement l M) :=
  ∀ᶠ u : AngleSlot M → ℝ in 𝓝 0, ∀ (hu : Box u) i j,
    HasDerivAt (fun s => physicalGradient W B P ρ η u (bump (displacement B ρ η u) j s) i)
      ((1 - (scoreMatrix N Y).map (evaluate (unitPoint u hu))) i j) 0

include p a hb model linkage in
theorem moving_derivative (c : Rows loc (marks l M) hr (1/8) (P.force + extra W P.coefficient U))
    (y : Rows loc (rawMark l M) hr (1/2) Y)
    (k : ClassicalTail.Stationary (P.force + extra W P.coefficient U) (half M) Y) :
    Matches W B P ρ η (P.force + extra W P.coefficient U) Y := by
  have q := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B ρ η)
  have m : ∀ᶠ x : Slot l M → ℝ in 𝓝 0, ∀ i, |x i| ≤ 1/2 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto _).abs.eventually (ge_mem_nhds (by norm_num))
  unfold Matches
  filter_upwards [(approaching B ρ η).eventually m,q.eventually linkage,
    trial_min B P U p a model hb,q.eventually inside,
    q.eventually (score_identity W B P U model linkage).eventually_nhds] with v hx hy g s w
  intro hv i j
  let x := displacement B ρ η v
  have f := full_equation W P U v x hv (fun i => (hx i).trans (by norm_num)) hy g
  have z := compare_real hr v _ Y c y k hv hx f
  have d := derivative_read hr v x Y (N := P.force + extra W P.coefficient U) y hv s z i j
  exact ((bump_coordinate x i j).sub d).congr_of_eventuallyEq
    (((bump_pair v x j).eventually w).mono fun _ he => he i)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
