import ParityMomentDirect
/-!
# Unit box estimates on the three mixed low–high variations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)

open YMCS.Conditioned Drift
variable (unit : ∀ j, ‖Y j‖ ≤ 1)

include v unit in
theorem unit_mem : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε) := by
  intro i
  simp only [Metric.mem_closedBall,dist_zero_right]
  exact (unit i).trans (contains_unit v)

include v old ht d unit in
theorem mark_unit (i : Fin 2) (b : ReferenceLead (s.φ i) f α) :
    |α * crossed T u f Y| ≤ s.w i := by
  have hy := unit_mem v Y unit
  have du : disk (atLow u) := by intro j; simpa [atLow] using d j
  have y := dual_norm s.p.s₂ s.ε u (v.D i) Y du (high_unit s.src Y hy)
    onlyOne (by norm_num : |(0:ℝ)| ≤ 1)
  unfold crossed
  rw [← Real.norm_eq_abs,← Complex.norm_real,← mark_cross v old ht T u Y i b du hy,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (s.wp i).le]
  exact mul_le_of_le_one_right (s.wp i).le (y.trans (s.unit_row v.pair i))

def slopePrice := ∑' i, majorant v.G v.P.t i

lemma slope_nn : 0 ≤ slopePrice v := tsum_nonneg (fun i => by unfold Drift.majorant; positivity)

include old ht d unit e in
theorem phase_unit (c : v.Shared) :
    |crossed T u h Y| ≤ slopePrice v := by
  have hy := unit_mem v Y unit
  unfold crossed
  rw [← phase_cross v old ht T u Y e c d hy]
  exact (Complex.abs_im_le_norm _).trans (Drift.slope_norm d (v.at_box Y hy)
    (by norm_num : |(0:ℝ)| ≤ 1))

#print axioms mark_unit
#print axioms phase_unit
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
