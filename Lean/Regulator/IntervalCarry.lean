import IntervalGeometry
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

def penalty (s : ℝ) (l : ℕ+) (x : Site (fine l H)) (y : Site H) :=
  Real.exp (s * dist (unitAt l.val x) (unitAt l.val (Cells.start l y)))

lemma smaller_distance {b : ℕ} (p : 0 < b) (l : ℕ+) (x y : Site (fine l H)) :
    dist (unitAt (l.val*b) x) (unitAt (l.val*b) y) ≤ dist (unitAt l.val x) (unitAt l.val y) := by
  rw [unitAt,unitAt,unitAt,unitAt,Path.scaled (by positivity),Path.scaled (by positivity),
    Nat.cast_mul,mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast p))) dist_nonneg

lemma one_input (p : 0 < b) (x : Site (fine l H)) (y : Site H) (Y : Series (Letter V))
    (g : cost (portion h B b y) Y ≤ L) :
    cost (portion h (Cells.start l ∘ B) (l.val*b) x) Y ≤ penalty s l x y * L := by
  have q := (move_up h B l b y Y).symm.le.trans g
  refine (moveCost (tag (Cells.start l ∘ B) (l.val*b)) h.le (unitAt (l.val*b) x)
    (unitAt (l.val*b) (Cells.start l y)) Y).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (smaller_distance p l x (Cells.start l y)) h.le)) q (by apply SpatialCost.nonneg) (Real.exp_pos _).le

def carries {ι : Type} [Fintype ι] (s : ℝ) (l : ℕ+) (x : Site (fine l H))
    (y : ι → Site H) (a : ι → ℝ) := ∑ i, |a i| * penalty s l x (y i)

lemma transport {ι : Type} [Fintype ι] (p : 0 < b) (x : Site (fine l H)) (y : ι → Site H)
    (a : ι → ℝ) (Y : ι → Series (Letter V)) (w : 0 ≤ L)
    (g : ∀ i, cost (portion h B b (y i)) (Y i) ≤ L)
    (m : carries s l x y a ≤ D) :
    cost (portion h (Cells.start l ∘ B) (l.val*b) x) (∑ i, a i • Y i) ≤ D*L := by
  refine (sumCost _ _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right m w))
  rw [carries,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [scaleCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_input h B p x _ _ (g i)) (abs_nonneg _)
end
end YMCS.AnalyticHistory.Powers
