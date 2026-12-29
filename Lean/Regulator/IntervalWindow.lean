import IntervalCharge
import JointWindow
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

open Torus.Vacuum.Slice.ScoreRows.Propagation.Conversion

theorem preset (l : ℕ+) {R J δ c d : ℝ} {n : ℕ}
    (a : 1 ≤ R) (u : 0 ≤ J) (e : δ ≤ 1/4)
    (p : 0 < n) (v : 0 ≤ c) (w : charge s c * d ≤ 1/2) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), EveryWindow l s R J δ ρ c d n := by
  have q : 0 ≤ cellCost s l := by unfold cellCost; positivity
  have A : 0 < R := by linarith
  have G : 0 < 1-δ := by linarith
  have small : ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      exposure (cellCost s l) n * (cellCost s l * expense ρ R J δ) ≤ 1/4 := by
    have z : Continuous (fun ρ : ℝ =>
        exposure (cellCost s l) n * (cellCost s l * expense ρ R J δ)) := by
      unfold expense
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul continuous_id))
    exact mem_nhdsWithin_of_mem_nhds ((z.tendsto 0).eventually
      (ge_mem_nhds (by simp [expense])))
  filter_upwards [small,self_mem_nhdsWithin] with ρ b k K L i j
  have y : 0 < ρ := k
  exact ⟨p,q,by unfold expense; positivity,i,j,v,le_rfl,b,w⟩

include h in
theorem weighted_windows (r : Room l D) {R J δ : ℝ} (a : 1 ≤ R) (u : 0 ≤ J) (e : δ ≤ 1/4) :
    ∃ n, 0 < n ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      EveryWindow l s R J δ ρ (input s D n) (rate l n) n := by
  obtain ⟨n,p,w⟩ := choose s r
  have v := mul_nonneg (zero_le_one.trans (start_one h)) (pow_nonneg r.nn n)
  exact ⟨n,p,preset l a u e p v w⟩
end
end YMCS.AnalyticHistory.Powers
