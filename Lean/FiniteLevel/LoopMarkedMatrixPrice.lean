import LoopMarkedMatrixTag
/-!
# The deterministic slot's tag and the exact incoming angular price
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
variable {N : Shape} (C : Fin n → Chart N t b) (a c : Fin n → Color)

lemma isolated (i : Fin n) :
    rootInput (packed C a c) (labels N) i = packed C a c i := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with u hu
  change ev (rc u) _ = ev (rc u) _
  have h := rc_unit hu
  have f := mask_disk (labels N i) h
  rw [rootInput,ev_touch _ _ h,ev_eq _ h,map_sum,ev_eq _ f,map_sum,← sum_sub_distrib,
    sum_eq_single i]
  · rw [ev_packed _ _ _ _ h]
    change ev (rc u) _ - ev (mask _ _) _ = _
    rw [ev_packed _ _ _ _ h,ev_packed _ _ _ _ f]
    simp [mask,labels,tagSet]
  · intro j _ hj
    change ev (rc u) _ - ev (mask _ _) _ = _
    rw [ev_packed _ _ _ _ h,ev_packed _ _ _ _ f]
    have e : mask (labels N i) (rc u) ∘ Sum.inl = rc u ∘ Sum.inl := by
      funext k
      simp [mask,labels,tagSet]
    rw [e]
    simp [mask,labels,tagSet,hj]
  · simp

variable (C₁ : Fin n → Chart (fine l M) t b) (anchor : Fin n → Site (fine l M))
    {σ : ℝ} (hσ : 0 ≤ σ)

theorem same_price (i : Fin n) :
    cost (incoming hσ (inSite (locate ∘ anchor)) (anchor i)) (packed C₁ a c i) ≤
      cost (incoming hσ (locate ∘ AnalyticHistory.tail) (anchor i))
        ((C₁ i).source (a i) (c i)) := by
  let p := inSite (locate ∘ anchor)
  have v : cost (incoming hσ p (anchor i)) (atom (degree _ i) 1) = 1 := by
    rw [atomCost]
    simp [incoming,w,degree,p,inSite]
  rw [packed]
  refine (attach p (angleRate l hσ) (Set.mem_singleton (locate (anchor i))) _ _).trans ?_
  rw [show cost (w p (angleRate l hσ) {locate (anchor i)}) (atom (degree _ i) 1) = 1 from v,
    one_mul]
  exact rename_price _ _ _ p (fun _ => rfl) _ _

theorem rooted_price (i : Fin n) :
    cost (incoming hσ (inSite (locate ∘ anchor)) (anchor i))
        (rootInput (packed C₁ a c) (labels _) i) ≤
      cost (incoming hσ (locate ∘ AnalyticHistory.tail) (anchor i))
        ((C₁ i).source (a i) (c i)) := by
  rw [isolated]
  exact same_price a c C₁ anchor hσ i

#print axioms isolated
#print axioms same_price
#print axioms rooted_price
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
