import IntervalRows
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

variable (P : Map (fine l H) H) (Q : Map H V)

structure Prices (h : 0 < s) (B : Site V → Site H) (b : ℕ) (L F : ℝ) (Q : Map H V) : Prop where
  link : ∀ i, cost (portion h B b (tail i)) (Q.rows i) ≤ L
  face : ∀ i, cost (portion h B b (feet i)) (faces Q i) ≤ F

lemma link_initial (i : Letter H) :
    cost (portion h id 1 (tail i)) ((basic H).rows i) = 1 := by
  change cost _ (variableRow i) = _
  rw [variableRow,atomCost]
  simp [portion,w,tag,Finsupp.support_single]

lemma link_hop (x : Site H) (i j a : Axis) :
    cost (portion h id 1 x) (links (basic H) a (x+Prediction.d H i) j) ≤ Real.exp s := by
  let y := x + Prediction.d H i
  have q : dist (unitAt 1 x) (unitAt 1 y) ≤ 1 := by
    rw [unitAt,unitAt,Path.scaled (by positivity),Nat.cast_one,inv_one,one_mul,dist_comm]
    exact (actualGrid H).hop x i
  refine (moveCost (tag (H := H) id 1) h.le (unitAt 1 x) (unitAt 1 y)
    ((basic H).rows ((y,j),a))).trans ?_
  have u := link_initial h ((y,j),a)
  rw [show cost (w (tag id 1) h.le {unitAt 1 y}) ((basic H).rows ((y,j),a)) = 1 from u,mul_one]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right h.le q)

lemma subtract {I : Type} (a : Weight (I →₀ ℕ)) (x y : Series I) :
    cost a (x-y) ≤ cost a x + cost a y := by
  have e := addCost a x ((-1:ℝ) • y)
  rw [scaleCost,neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at e
  exact e

def faceStart (s : ℝ) := 4 * Real.exp s

lemma basic_prices (H : Shape) : Prices h id 1 1 (faceStart s) (basic H) := by
  refine ⟨fun i => (link_initial h i).le,fun i => ?_⟩
  rw [faces,Path.curl]
  refine (subtract _ _ _).trans ((add_le_add (subtract _ _ _) le_rfl).trans
    ((add_le_add (add_le_add (addCost _ _ _) le_rfl) le_rfl).trans ?_))
  let x := feet i
  let a := color i.1
  let j := axis i.1
  let k := i.2
  have e : cost (portion h id 1 x) (links (basic H) a x j) = 1 := link_initial h ((x,j),a)
  have f : cost (portion h id 1 x) (links (basic H) a x k) = 1 := link_initial h ((x,k),a)
  unfold faceStart
  change cost _ (links (basic H) a x j) + cost _ (links (basic H) a (x+Prediction.d H j) k)
    + cost _ (links (basic H) a (x+Prediction.d H k) j) + cost _ (links (basic H) a x k) ≤ _
  linarith only [e,f,link_hop h x j k a,link_hop h x k j a,Real.one_le_exp h.le]
end
end YMCS.AnalyticHistory.Powers
