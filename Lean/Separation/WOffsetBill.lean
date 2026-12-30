import WOffsetCost
/-! The time average of the uncut contact majorant is bounded uniformly in the mesh. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {S m : ℕ} {θ D : ℝ}

def charge (θ D : ℝ) := 40 * Real.exp θ * D^θ / (1-θ)

theorem window_cost (z : 0 < S) (p : 0 < m) (u : 0 ≤ θ) (v : θ < 1)
    (fit : (S:ℝ) ≤ m*D) :
    2 * ∑ j ∈ range m, major θ S j ≤ m * charge θ D := by
  have s : (0:ℝ) < S := by exact_mod_cast z
  have t : (0:ℝ) < m := by exact_mod_cast p
  have w : 0 < 1-θ := by linarith
  have x := (div_le_iff₀ s).mp (strip_average u v z m)
  have e : ((m:ℝ)/S)^(1-θ) = (m/S:ℝ) * ((S:ℝ)/m)^θ := by
    rw [Real.rpow_sub (div_pos t s),Real.rpow_one,
      ← inv_div (m:ℝ) (S:ℝ),Real.inv_rpow (by positivity),div_eq_mul_inv]
  rw [e] at x
  have q := Real.rpow_le_rpow (div_nonneg s.le t.le)
    (show (S:ℝ)/m ≤ D by rw [div_le_iff₀ t,mul_comm]; exact fit) u
  simp only [major,← mul_sum,charge]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x
    (show 0 ≤ 20*Real.exp θ by positivity)) (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  calc
    _ = (m:ℝ) * (40 * Real.exp θ * ((S:ℝ)/m)^θ / (1-θ)) := by field_simp; ring
    _ ≤ _ := by gcongr

#print axioms window_cost

end YMCS.Torus.WilsonLoop.Time.Separation
