import TorusTransfer
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)


def unitAt (b : ℕ) (x : Site H) := resize (b:ℝ)⁻¹ (locate x)
def tag (B : Site V → Site H) (b : ℕ) (e : Letter V) := unitAt b (B (tail e))
def portion (h : 0 < s) (B : Site V → Site H) (b : ℕ) (x : Site H) :=
  w (tag B b) h.le {unitAt b x}

def zoom (l : ℕ+) (b : ℕ) (x : Point H (b:ℝ)⁻¹) :=
  unitAt (l.val*b) (Cells.start l x.get)

lemma zoom_iso (l : ℕ+) (b : ℕ) (H : Shape) :
    Isometry (zoom (H := H) l b) := by
  apply Isometry.of_dist_eq
  intro x y
  have w := (Path.isometry l H).dist_eq (locate x.get) (locate y.get)
  rw [corner,corner,Path.scaled (ratio_pos l).le] at w
  change Path.ratio l * dist (locate (Cells.start l x.get)) (locate (Cells.start l y.get)) =
    dist (locate x.get) (locate y.get) at w
  rw [zoom,zoom,unitAt,unitAt,Path.scaled (by positivity),Nat.cast_mul,mul_inv_rev,mul_assoc]
  change (b:ℝ)⁻¹ * (Path.ratio l * _) = _
  rw [w]
  change (b:ℝ)⁻¹ * (|(1:ℝ)| * length x.get y.get) = |(b:ℝ)⁻¹| * length x.get y.get
  rw [abs_one,one_mul,abs_of_nonneg (by positivity)]

lemma move_up (l : ℕ+) (b : ℕ) (y : Site H) (Y : Series (Letter V)) :
    cost (portion h B b y) Y =
    cost (portion h (Cells.start l ∘ B) (l.val*b) (Cells.start l y)) Y := by
  rw [cost,cost]
  apply tsum_congr
  intro m
  have e := (zoom_iso l b H).diam_image ({unitAt b y} ∪ tag B b '' (m.support : Set (Letter V)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at e
  simp only [portion,w]
  rw [← e]
  rfl
end
end YMCS.AnalyticHistory.Powers
