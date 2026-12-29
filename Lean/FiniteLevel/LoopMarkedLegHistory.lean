import LoopMarkedWeightedTest

/-!
# A distinguished scalar or pair in an arbitrary admissible complex history
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable {ρ : ℝ} (r₀ : 0 < ρ)
    (u₀ : UnitRows (TwoFields.corners l M) hσ
      (locate ∘ AnalyticHistory.tail) (rawRow W ρ))

namespace Leg
open scoped Matrix.Norms.Operator
variable (D V : Leg (fine l M))
variable (i j a c : Color)

include mv W src hb rt ok r₀ u₀

theorem trace_history :
    let U := biased s P E t G ε δ 0 W
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (D.traceProbe W ε) - D.traceLead W ε δ‖ ≤
      allowance hσ (locate ∘ AnalyticHistory.tail) (D.centerSeries (rawRadius s ρ)) o s *
        (High.expense δ 4 * ε^4) := by
  have h := row_test_at mv W src hσ r₀ u₀ (D.center_read _) (d:=2) (by exact ⟨1,rfl⟩)
    D.center_unit D.center_bound D.center_cont (second_limit mv W D)
  obtain ⟨p,d,_⟩ := physical_disc src
  rw [← second_mean mv W D (div_pos d p)]
  exact h.budget W src hb P hσ rt q o ok u₀

theorem tensor_history :
    let U := biased s P E t G ε δ 0 W
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (D.pairProbe W V ε i j a c) - D.tensorLead W V ε δ i j a c‖ ≤
      2 * (allowance hσ (locate ∘ AnalyticHistory.tail)
        (D.paired V (rawRadius s ρ) i j a c) o s * (High.expense δ 4 * ε^4)) := by
  have h := row_test_at mv W src hσ r₀ u₀ (D.pair_read V _ i j a c) (d:=2) (by exact ⟨1,rfl⟩)
    (D.pair_unit V i j a c) (D.pair_bound V i j a c) (D.pair_cont V i j a c)
    (pair_limit mv W D V i j a c)
  obtain ⟨z,k⟩ := h.budget W src hb P hσ rt q o ok u₀
  obtain ⟨p,d,_⟩ := physical_disc src
  rw [pair_mean mv W D V i j a c (div_pos d p)] at k
  refine ⟨z,?_⟩
  have eq (x y : ℂ) : 2*x-y = 2*(x-y/2) := by ring
  rw [double,eq,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left k zero_le_two

#print axioms trace_history
#print axioms tensor_history
end Leg
end YMCS.Torus.WilsonLoop.Marked.Ball
