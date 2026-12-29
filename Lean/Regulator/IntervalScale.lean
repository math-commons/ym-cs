import IntervalIteration
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

variable (P : Map (fine l H) H) (Q : Map H V)

def factor (l : ℕ+) (n : ℕ) : ℕ+ := ⟨l.val^n,by positivity⟩
def rate (l : ℕ+) (n : ℕ) := (Path.ratio l)^n
def input (s D : ℝ) (n : ℕ) := faceStart s * D^n

structure Room (l : ℕ+) (D : ℝ) : Prop where
  one : 1 ≤ D
  strict : D^4 < (l.val:ℝ)

lemma Room.le (r : Room l D) : D*Path.ratio l ≤ 1 := by
  rw [Path.ratio,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (show D ≤ D^4 by simpa using pow_le_pow_right₀ r.one (by decide : 1 ≤ 4)).trans
    r.strict.le

lemma Room.nn (r : Room l D) : 0 ≤ D := zero_le_one.trans r.one

lemma rate_eq (l : ℕ+) (n : ℕ) : Path.ratio (factor l n) = rate l n := by
  simp [factor,rate,Path.ratio]

include h in
lemma start_one : 1 ≤ faceStart s := by unfold faceStart; linarith [Real.one_le_exp h.le]

include h in
lemma link_cost (r : Room l D) (n : ℕ) :
    rise l D n ≤ min 1 (input s D n * Path.ratio (factor l n)) := by
  rw [rate_eq,rate,input,rise]
  refine le_min (pow_le_one₀ (mul_nonneg r.nn (ratio_pos _).le) r.le)
    ?_
  rw [mul_pow,mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg r.nn _) (pow_nonneg (ratio_pos _).le _))
    (start_one h)

lemma face_cost (l : ℕ+) (s D : ℝ) (n : ℕ) :
    fall l s D n = input s D n * Path.ratio (factor l n) * Path.ratio (factor l n) := by
  rw [rate_eq,rate,input,fall,mul_pow,mul_pow]
  ring
end
end YMCS.AnalyticHistory.Powers
