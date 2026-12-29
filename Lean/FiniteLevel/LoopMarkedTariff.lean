import LoopMarkedParcelPrice
/-!
# Uniform matrix and inherited prices suffice for both the total and the root constraints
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
variable {N : Shape} {w₁ y : ℝ}
    {T : Series (Var (fine l M) n)}
    {C : Fin n → Chart (fine l M) t b}
    (a c : Fin n → Color)

def MatrixPrice (l : ℕ+) (hσ : 0 ≤ σ) (q : Fin n → Site N)
    (C : Fin n → Chart N t b) (w₁ : ℝ) : Prop :=
  ∀ i a c, cost (w (locate ∘ AnalyticHistory.tail) (angleRate l hσ) {locate (q i)})
    ((C i).source a c) ≤ w₁

def MixedPrice (l : ℕ+) (hσ : 0 ≤ σ) (q : Fin n → Site N)
    (T : Series (Var N n)) (r : ℝ) : Prop :=
  Inherited T ∧ ∀ i, cost (indexed l hσ q i) (touch (labels N i) T) ≤ r

def crowd (σ : ℝ) (q : Fin n → Site (fine l M)) (x : Free l M) :=
  ∑ i, kernel σ x (q i)

def tariff (s : Scale l m H) := 4 * Real.exp 8 / quota s

lemma tariff_nn (s : Scale l m H) : 0 ≤ tariff s :=
  div_nonneg (by positivity) (zero_le_one.trans quota_one)

variable (cm : MatrixPrice l hσ q C w₁) (hy : 0 < y)
    (rt : MixedPrice l hσ q T (y*w₁))

include cm in
lemma source_price (i : Fin n) :
    cost (arrives hσ q i) (packed C a c i) ≤ w₁ :=
  (same_price a c C q hσ i).trans (cm i _ _)

lemma crowd_sum (F : Fin n → Series (Var (fine l M) n)) (x : Free l M)
    (g : ∀ i, cost (arrives hσ q i) (F i) ≤ w₁) :
    demand hσ (inSite (locate ∘ q)) F q x ≤ crowd σ q x * w₁ := by
  rw [demand,crowd,Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g i) (Real.exp_pos _).le

include cm hy rt

theorem combined_demand (x : Free l M) :
    demand hσ (inSite (locate ∘ q)) (packed C a c) q x +
    demand hσ (inSite (locate ∘ q)) (Parcel.list T y) q x ≤ 2 * (crowd σ q x * w₁) := by
  rw [two_mul]
  exact add_le_add (crowd_sum hσ q _ x (source_price hσ q a c cm))
    (crowd_sum hσ q _ x fun i => (Parcel.prices rt.1 hy _ i (rt.2 i)).1)

theorem joint_tariff (s : Scale l m H) (i : Fin n) :
    augmentedPrice hσ (inSite (locate ∘ q)) (packed C a c)
      (labels _) q (Parcel.list T y) s i ≤ tariff s * w₁ := by
  have p : ∀ X : Series (Var (fine l M) n), cost (arrives hσ q i) X ≤ w₁ →
      allowance hσ (inSite (locate ∘ q)) X (q i) s ≤ 2*Real.exp 8*w₁/quota s :=
    fun _ e => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (by positivity)) (zero_le_one.trans quota_one)
  rw [augmentedPrice,isolated]
  exact (add_le_add (p _ (source_price hσ q a c cm i))
    (p _ (Parcel.prices rt.1 hy _ i (rt.2 i)).2)).trans_eq (by unfold tariff; ring)

#print axioms source_price
#print axioms crowd_sum
#print axioms combined_demand
#print axioms joint_tariff
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

