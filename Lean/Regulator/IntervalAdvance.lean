import IntervalBegin
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

variable (P : Map (fine l H) H) (Q : Map H V)

variable (r : Single l s D P) (q : Prices h B b L F Q)

include r q in
lemma advance (p : 0 < b) (a : 0 ≤ L) (u : 0 ≤ F) :
    Prices h (Cells.start l ∘ B) (l.val*b)
      (D*Path.ratio l*L) (D*Path.ratio l*Path.ratio l*F) (P.join Q) := by
  constructor
  · intro i
    obtain ⟨x,e,t⟩ := r.link i
    change cost _ (subst (P.rows i) Q.rows) ≤ _
    rw [e,pull_sum]
    simp only [readsRow]
    exact transport h B p _ tail x Q.rows a q.link t
  · intro i
    obtain ⟨x,e,t⟩ := r.curl i
    rw [← pull_faces,e,pull_sum]
    simp only [basic_faces]
    exact transport h B p _ feet x (faces Q) u q.face t

def rise (l : ℕ+) (D : ℝ) (n : ℕ) := (D*Path.ratio l)^n
def fall (l : ℕ+) (s D : ℝ) (n : ℕ) :=
  (D*Path.ratio l*Path.ratio l)^n * faceStart s

structure Product (l : ℕ+) (h : 0 < s) (D : ℝ) (n : ℕ) (B : Site V → Site H)
    (Q : Map H V) : Prop where
  size : ∀ i, (H i).val = l.val^n * (V i).val
  start : ∀ x i, (B x i).val = l.val^n * (x i).val
  dest : ∀ x i, (Q.dest x i).val = (x i).val / l.val^n
  bounds : Prices h B (l.val^n) (rise l D n) (fall l s D n) Q

lemma empty_product (l : ℕ+) (D : ℝ) (V : Shape) :
    Product l h D 0 id (basic V) := by
  refine ⟨by simp,by simp,by simp [basic,Arrow.same],?_⟩
  simpa only [pow_zero,rise,fall,one_mul] using basic_prices h V

lemma parent_val (x : Site (fine l H)) (i : Axis) :
    (parent l H x i).val = (x i).val / l.val := by
  rw [parent]
  exact ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul (show 0 < l.val from l.property)).mpr
    (by rw [mul_comm]; exact ZMod.val_lt _))
end
end YMCS.AnalyticHistory.Powers
