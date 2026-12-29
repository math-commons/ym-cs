import ChartSeparation
import ReadTrial
import WilsonValue
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

def Paid (hr : 0 ≤ r) (K y β : ℝ) (A : Field M → ℝ) :=
  ∃ G : Dens M, pays hr K G ∧ ∀ u, Propagation.Box u →
    YMCS.SeriesGradient.total G u = (normalizedAction β A (lift (atField y u)) : ℂ)

theorem start (hr : 0 ≤ r) {T : Axis → Series Axis} (g : Recipe ρ b T) (p : 0 < ρ)
    (u : ρ ≤ 1/128) (β : ℝ) (e : 0 < β) (M : Shape) :
    Paid hr (3*facePrice r ρ) b β (fun U : Field M => β * Torus.energy U) := by
  obtain ⟨G,s,t⟩ := initial_raw hr M g p u
  refine ⟨G,s,fun v hv => ?_⟩
  rw [t v hv,normalizedAction,mul_div_cancel_left₀ _ e.ne']

def toFree (l : ℕ+) (M : Shape) (z : ℝ) : Propagation.Lift l M :=
  fun i => z • freeIn i.1 i.2

theorem free_price (hr : 0 ≤ r) (l : ℕ+) (M : Shape) (p : 0 < b) (e : b ≤ 1) :
    accepts hr 1 (toFree l M b) := by
  intro i
  rw [toFree,scaleCost,abs_of_pos p]
  exact (mul_le_of_le_one_right p.le (free_fit _ _ _)).trans e

theorem free_point (p : 0 < b) (e : b ≤ 1) (v : Letter l M → ℝ) (hv : Propagation.Box v) :
    Propagation.Box (b • unpack (fill (jointCL l M v).2)) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos p]
  refine (mul_le_of_le_one_right p.le ?_).trans e
  rw [unpack,fill]
  split
  · simp
  · exact hv _

theorem on_angles (v : Letter l M → ℝ) (hv : Propagation.Box v) (i : AngleSlot (fine l M)) :
    evaluate (unitPoint v hv) (toFree l M b i) =
      ((b • unpack (fill (jointCL l M v).2)) i:ℂ) := by
  rw [toFree,map_smul,free_eval,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
  rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
