import LoopMarkedCarryCost
/-!
# Rounding an arbitrary number of tags to the parent sites costs just two endpoint errors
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
open ScoreRows.Propagation
variable {N : Shape}

def inside (q : Fin n → Site N) : Var N n → Point N 1 :=
  Sum.elim (locate ∘ AnalyticHistory.tail) (locate ∘ q)

def indexed (l : ℕ+) (hσ : 0 ≤ σ) (q : Fin n → Site N) (i : Fin n) :=
  w (inside q) (angleRate l hσ) {locate (q i)}

def parents (q : Fin n → Site (fine l M)) := parent l M ∘ q

def areaOf {Y : Type} (y : Y) (p : J → Y) (m : J →₀ ℕ) :=
  {y} ∪ p '' (m.support : Set J)

lemma near (j : Var M n) :
    dist (pin l M (inside (parents q) j)) (target q j) ≤ 3 := by
  cases j with
  | inl j =>
    change dist (target q (.inl j)) (target q (.inl j)) ≤ 3
    simp
  | inr i => exact pin_bound (q i)

lemma each_near (i : Fin n) (m : Var M n →₀ ℕ)
    (x : Point M 1) (hx : x ∈ areaOf (locate (parents q i)) (inside (parents q)) m) :
    ∃ y ∈ areaOf (scaledSite l (q i)) (target q) m, dist (pin l M x) y ≤ 3 := by
  rcases hx with g|⟨j,hj,rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp g
    exact ⟨_,Or.inl rfl,pin_bound _⟩
  exact ⟨_,Or.inr ⟨j,hj,rfl⟩,near q j⟩

lemma diam_round (i : Fin n) (m : Var M n →₀ ℕ) :
    Metric.diam (areaOf (locate (parents q i)) (inside (parents q)) m) ≤
    Metric.diam (areaOf (scaledSite l (q i)) (target q) m) + 6 := by
  apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg (by norm_num))
  intro x hx y hy
  obtain ⟨x',u,k⟩ := each_near q i m x hx
  obtain ⟨y',v,g⟩ := each_near q i m y hy
  rw [← (iso l M).dist_eq x y]
  linarith only [dist_triangle (pin l M x) x' (pin l M y),dist_triangle x' y' (pin l M y),
    Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded u v,k,(dist_comm y' _).trans_le g]

#print axioms near
#print axioms each_near
#print axioms diam_round
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

