import TrialReadout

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



abbrev PairOfFields (l : ℕ+) (M : Shape) := (AngleSlot M → ℝ) × (Slot l M → ℝ)

def physicalGradient (ρ η : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (i : Slot l M) :=
  -((4*P.coefficient) • ∑ j, basis W i j •
    deriv (fun s => (trial B ρ η u (bump x j s) : ℂ)) 0)

lemma bump_pair (j : Slot l M) :
    Tendsto (fun t => (u,bump x j t)) (𝓝 0) (𝓝 (u,x)) := by
  have e : Continuous (bump x j) := continuous_const.add (continuous_id.smul continuous_const)
  have w := e.tendsto 0
  rw [show bump x j 0 = x by simp [bump]] at w
  exact tendsto_const_nhds.prodMk_nhds w

include model linkage in
theorem score_identity :
    ∀ᶠ z : PairOfFields l M in 𝓝 0, ∀ i,
      physicalGradient W B P ρ η z.1 z.2 i = (z.2 i : ℂ) -
        evaluateReal ((P.force + extra W P.coefficient U) i) (argument z.1 z.2) := by
  filter_upwards [linkage,model.eventually_nhds,
    (continuous_fst.tendsto (0:PairOfFields l M)).eventually boxes,
    (continuous_snd.tendsto (0:PairOfFields l M)).eventually boxes] with z e b hu hx
  obtain ⟨g,q,y⟩ := e
  have f (j) : deriv (fun s => (trial B ρ η z.1 (bump z.2 j s) : ℂ)) 0 =
      g j + (1/4:ℝ) • highDot U z.1 z.2 j := by
    apply HasDerivAt.deriv
    exact ((q j).add (high_deriv U z.1 z.2 hu hx j)).congr_of_eventuallyEq
      (((bump_pair z.1 z.2 j).eventually b).mono fun _ he => he.symm)
  intro i
  rw [physicalGradient,Pi.add_apply,sum_read (box_arg z.1 z.2 hu hx),
    extra_real W U z.1 z.2 _ hu hx,y i]
  simp only [f,smul_add,sum_add_distrib,smul_sum]
  have m (j) : (4*P.coefficient) • (basis W i j • ((1/4:ℝ) • highDot U z.1 z.2 j)) =
      P.coefficient • (basis W i j • highDot U z.1 z.2 j) := by
    rw [smul_comm (basis W i j),smul_smul,show 4*P.coefficient*(1/4) = P.coefficient by ring]
  simp_rw [m]
  abel

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
