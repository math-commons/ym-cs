import ParityComplexPair
/-!
# Error bounds on the quadratic coefficient of each complex pair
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

def WithinMean (f : ℝ → ℝ) (y D : ℝ) :=
  ∃ x : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 x) ∧ |x-y| ≤ D

namespace WithinMean
variable {f g : ℝ → ℝ} {x y D E : ℝ}

lemma add (a : WithinMean f x D) (b : WithinMean g y E) :
    WithinMean (fun t => f t + g t) (x+y) (D+E) := by
  obtain ⟨r,h,c⟩ := a
  obtain ⟨s,k,j⟩ := b
  refine ⟨r+s,h.add k,?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add c j)

lemma congr (a : WithinMean f x D) (k : ∀ t, f t = g t) :
    WithinMean g x D := by rw [← funext k]; exact a

lemma limit (a : WithinMean f x D) (e : Tendsto f (𝓝[≠] 0) (𝓝 y)) : |y-x| ≤ D := by
  obtain ⟨r,h,c⟩ := a
  rw [tendsto_nhds_unique e h]
  exact c
end WithinMean

def directProbe (s : PairStep 1) (u : AngleSlot s.M → ℝ) (t : ℝ) :=
  (Probe.second (fun r : ℝ => s.covariance (expPoint s.p.t (r • u))) t).im

include d

theorem direct_cost {N : ℕ} {x : ℝ}
    (a : Tendsto (fun t => (Probe.second (fun r : ℝ => v.directAt (2*N) (r • u)) t).im)
      (𝓝[≠] 0) (𝓝 x)) :
    WithinMean (directProbe s u) x (retainedBudget s N) := by
  obtain ⟨D,_,h,k⟩ := v.second_error N
  have c := (Complex.continuous_im.tendsto _).comp (k u d)
  refine ⟨x + (Degrees.ray u D 1).im,?_,?_⟩
  · exact (a.add c).congr (fun t => by
      simp only [Function.comp_def,Complex.sub_im,add_sub_cancel,directProbe])
  rw [add_sub_cancel_left,Degrees.unit u d]
  exact (Complex.abs_im_le_norm _).trans
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans h))

include v in
theorem lowest_cost : WithinMean (directProbe s u) 0 (retainedBudget s 1) := by
  apply direct_cost v u d
  simp [pair_below,Probe.second]

include v old ht in
theorem mixed_cost {w : ℝ} (h₀ : s.TestField 0 (s.φ 0) b) (h₁ : s.TestField 1 (s.φ 1) w) :
    WithinMean (directProbe s u) (complexPair T u (s.φ 0) (s.φ 1)).im (retainedBudget s 2) := by
  have p : disk (atLow u) := by intro j; simpa [atLow] using d j
  exact direct_cost v u d ((Complex.continuous_im.tendsto _).comp
    (complex_second v old ht T u p h₀ h₁))

#print axioms direct_cost
#print axioms lowest_cost
#print axioms mixed_cost
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
