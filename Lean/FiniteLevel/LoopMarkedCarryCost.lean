import LoopMarkedDiscountCost
/-!
# Physical incident costs of the inherited activity after one signed transition
-/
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
variable {σ : ℝ} (hσ : 0 ≤ σ)
    (q : Fin n → Site (fine l M))
    (o : Site (fine l M))

def arrives (hσ : 0 ≤ σ) (q : Fin n → Site (fine l M)) (i : Fin n) :=
  incoming hσ (inSite (locate ∘ q)) (q i)

def leaves (hσ : 0 ≤ σ) (q : Fin n → Site (fine l M)) (i : Fin n) :=
  outgoing (outSite (locate ∘ q)) hσ (q i)

lemma leaves_w (i : Fin n) (Z : Series (Var M n)) :
    cost (leaves hσ q i) Z = cost (w (target q) hσ {scaledSite l (q i)}) Z := by
  apply tsum_congr
  intro m
  simp [leaves,outgoing,Marked.anchor,SpatialCost.actual,SpatialCost.positions,w,target]

lemma static_quarter (h : Quarter hσ D)
    (R : Series (Var (fine l M) n)) (off : cut (angular _ _) R = 0) (i : Fin n) :
    cost (leaves hσ q i) (subst R (static n D)) ≤ cost (arrives hσ q i) R * (1/4) := by
  let π := Ward.Path.resize (1/(l.val:ℝ)) (M:=fine l M)
  have g (x y : Point (fine l M) 1) :
      σ * dist (π x) (π y) ≤ (2*σ)*(1/(l.val:ℝ)) * dist x y := by
    unfold π
    rw [Ward.Path.scaled (by positivity)]
    nlinarith only [mul_nonneg hσ
      (mul_nonneg (show 0 ≤ 1/(l.val:ℝ) by positivity) (dist_nonneg (x:=x) (y:=y)))]
  have k := Discount.cost_subst (target q) hσ (inSite (locate ∘ q)) (angleRate l hσ)
    {locate (q i)} π R (static n D) (angular _ _) g (static_unit hσ q h)
    (static_low hσ q h) off (by norm_num)
  rw [Set.image_singleton] at k
  rw [leaves_w]
  exact k

theorem carry_cost (h : Quarter hσ D)
    {R : Series (Var (fine l M) n)} {Z : Series (Var M n)}
    (inc : Inherited R) {f : Fin n → ℝ}
    (bill : Incident (outSite (locate ∘ q)) hσ (labels M) q Z f) (i : Fin n) :
    cost (leaves hσ q i) (touch (labels M i) (carry D R Z)) ≤
      cost (arrives hσ q i) (touch (labels _ i) R) * (1/4) + f i := by
  have k : cut (angular _ _) (touch (labels _ i) R) = 0 := by
    rw [cut_touch,inc.2,touch,cut_blank,sub_self]
  have e := bill i (fun _ => True)
  rw [retain_all] at e
  have a (U V : Series (Var M n)) :
      touch (labels M i) (U + V) = touch (labels M i) U + touch (labels M i) V := by
    simpa using touch_linear (labels M i) U V 1
  rw [carry,a,static_touch (fun j => (boundNorm _ _).trans ((h j).trans (by norm_num))),
    touch_comm (labels M i)]
  exact (addCost _ _ _).trans (add_le_add (static_quarter hσ q h _ k i)
    ((touch_cost _ _ _).trans e))

#print axioms leaves_w
#print axioms static_quarter
#print axioms carry_cost
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

