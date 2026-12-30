import WSignedDistances
/-! A positive trial strength followed by an interval of admissible side fractions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

def signalFloor (ρ : ℝ) (p : ℕ) := ρ / (4096*(p:ℝ)^2)

theorem choose_strength (K : ℝ) {p : ℕ} (g : 0 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ 0 < signalFloor ρ p ∧ signalFloor ρ p ≤ 1 ∧
      3*K*ρ ≤ 1 ∧ coefficient d * (3*K*ρ) ≤ 1 ∧
      16*(coefficient d * (3*K*ρ))^3 < (signalFloor ρ p)^2 / 400 := by
  let q := 1 / (4096*(p:ℝ)^2)
  have v : 0 < q := by unfold q; positivity
  have f (x : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ), x*r < 1 := by
    have a : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact ((a.const_mul x).eventually (gt_mem_nhds (by simp)))
  have t : Tendsto (fun r : ℝ => 16*(coefficient d*(3*K))^3*r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (16*(coefficient d*(3*K))^3)
  obtain ⟨r,hr,a,b,c,e⟩ := ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)).and ((f q).and ((f (3*K)).and
    ((f (coefficient d*(3*K))).and (t.eventually (gt_mem_nhds
      (show 0 < q^2 / 400 by positivity))))))).exists
  have pr : 0 < r := hr
  have y : signalFloor r p = q*r := by unfold signalFloor q;ring
  refine ⟨r,pr,by rw [y];positivity,by rw [y];exact a.le,b.le,by linarith only [c],?_⟩
  rw [y]
  linarith only [mul_lt_mul_of_pos_right e (sq_pos_of_pos pr)]

def tolerance (x α : ℝ) := α + x*(10*α)^2

lemma side_threshold (x : ℝ) (l : ℕ+) (h : ℕ)
    (g : 16*(coefficient d*C)^3 < A^2/400) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, tolerance x α ≤ 1/2 ∧
      16 * residue w b d l (10*α*h) C + 36*tolerance x α < A^2/400 := by
  have v : Continuous (tolerance x) := by unfold tolerance;fun_prop
  have u : Continuous (fun α : ℝ => 16 * residue w b d l (10*α*h) C + 36*tolerance x α) := by
    unfold residue
    fun_prop
  filter_upwards [v.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.eventually
    (gt_mem_nhds (show tolerance x 0 < 1/2 by norm_num [tolerance])),
    u.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.eventually
      (gt_mem_nhds (by simpa [residue,tolerance] using g))] with _ a b
  exact ⟨a.le,b⟩

#print axioms choose_strength
#print axioms side_threshold

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
