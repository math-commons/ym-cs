import ScoreAssembly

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


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

theorem assembled_local (a : Cancels W P) :
    LocalScore W (assembleScore W P U) := by
  let z₀ := (0 : Variables l M)
  filter_upwards [(continuous_snd.tendsto z₀).eventually a,
    (continuous_fst.tendsto z₀).eventually boxes,
    (continuous_snd.tendsto z₀).eventually boxes.eventually_nhds] with z q hu hx
  obtain ⟨g,t,b⟩ := q
  let d := highDot U z.1 z.2
  refine ⟨fun i => g i + (1/4:ℝ) • d i,?_,?_⟩
  · intro i
    have f := ((t i).const_add (∑ j, evaluateReal (P.low j) z.1)).add
      (high_deriv U z.1 z.2 hu hx.self_of_nhds i)
    apply f.congr_of_eventuallyEq
    have k : Tendsto (bump z.2 i) (𝓝 0) (𝓝 z.2) := by
      exact (continuous_snd.tendsto z).comp (bump_pair z.1 z.2 i)
    exact (k.eventually hx).mono fun _ e => quarter W P U z.1 _ hu e
  intro i
  rw [show (assembleScore W P U).force = extra W P.coefficient U from rfl,
    extra_real W U z.1 z.2 _ hu hx.self_of_nhds,
    show (assembleScore W P U).coefficient = P.coefficient from rfl]
  simp only [smul_add,sum_add_distrib,← add_assoc,b i,zero_add]
  rw [smul_sum,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_comm (basis W i j) (1/4:ℝ),smul_smul (4*P.coefficient) (1/4:ℝ),
    show 4*P.coefficient*(1/4) = P.coefficient by ring]

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
