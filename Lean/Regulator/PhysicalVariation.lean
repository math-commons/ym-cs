import CriticalValue
import LastLink
import UnrotatedCurl
/-! Apply constrained differentiation to the selected *compact* minimum. -/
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

include old ht

theorem critical_path :
    Critical (energy l M β τ A) (atStationary B)
      (ContinuousLinearMap.fst ℝ _ _) (assemble M) := by
  refine ⟨regular_energy old,(assemble M).contDiff.contDiffAt.prodMk (regular_path B old ht),
    station_zero B,rfl,?_⟩
  filter_upwards [station_equation B old,
    (station_tends B).eventually ((regular_energy old).eventually (by simp))] with z s r
  rintro ⟨a,b⟩ (h : a = 0)
  subst a
  exact (eval_score (r.differentiableAt (by simp)) b).symm.trans (by rw [s]; rfl)

def tangent (u : Vars M) : JointPoint l M :=
  (assemble M u,response B (assemble M u))

lemma tangent_eq (u : Vars M) : D₁ (atStationary B) 0 u = tangent B u := by
  obtain ⟨o,r,h,_⟩ := data old
  have a := der (stationary_branch B r o ht h).1
  rw [← (assemble M).map_zero] at a
  have f := a.comp 0 (assemble M).hasFDerivAt
  rw [map_zero] at f
  exact DFunLike.congr_fun ((assemble M).hasFDerivAt.prodMk f).fderiv u

theorem at_cubic (a b c : Vars M) :
    D₃ (value (β/l.val) B.output) 0 a b c =
    D₃ (energy l M β τ A) 0 (tangent B a) (tangent B b) (tangent B c) := by
  rw [(same₃ (value_eq B)).self_of_nhds,(critical_path B old ht).cubic,
    tangent_eq B old ht,tangent_eq B old ht,tangent_eq B old ht]

def bend (a b : Vars M) := D₂ (atStationary B) 0 a b

theorem bend_eq (a b : Vars M) (x : Space2 l M) :
    D₂ (energy l M β τ A) 0 (bend B a b) (0,x) =
      -D₃ (energy l M β τ A) 0 (tangent B a) (tangent B b) (0,x) := by
  rw [bend,(critical_path B old ht).second_equation a b (w := (0,x)) rfl,
    tangent_eq B old ht,tangent_eq B old ht]

set_option maxHeartbeats 500000 in
theorem at_quartic (a b c d : Vars M) :
    D₄ (value (β/l.val) B.output) 0 a b c d =
      D₃ (energy l M β τ A) 0 (tangent B a) (bend B b c) (tangent B d) +
      (D₃ (energy l M β τ A) 0 (tangent B b) (bend B a c) (tangent B d) +
       (D₃ (energy l M β τ A) 0 (bend B a b) (tangent B c) (tangent B d) +
        D₄ (energy l M β τ A) 0 (tangent B a) (tangent B b) (tangent B c) (tangent B d))) := by
  have h : D₄ (value (β/l.val) B.output) 0 = D₄ (energy l M β τ A ∘ atStationary B) 0 :=
    (same₁ (same₃ (value_eq B))).self_of_nhds
  rw [h]
  simpa only [tangent_eq B old ht,bend] using (critical_path B old ht).quartic a b c d

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
