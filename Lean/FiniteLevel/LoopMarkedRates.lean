import LoopMarkedTariff
/-!
# The incident return is contractive and the zero-angle charge has an explicit fourth-order price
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
variable (cm : MatrixPrice l hσ q C w₁) (hy : 0 < y)
    (rt : MixedPrice l hσ q T (y*w₁))
    {ρ : ℝ} {U : Fin n → Model l M ε δ} {Z : Series (Var M n)}

def price2 (s : Scale l m H) (δ : ℝ) := tariff s * (1048576/δ)^2

def price4 (s : Scale l m H) (δ ρ : ℝ) :=
  fourthScale δ ρ * tariff s + 2 * fee s δ

def Calculated (q : Fin n → Site (fine l M)) (a c : Fin n → Color)
    (U : Fin n → Model l M ε δ) (Z : Series (Var M n)) (hσ : 0 ≤ σ) (r : ℝ) : Prop :=
  ∀ i, cost (leaves hσ q i) (touch (labels M i) (deposit Z) -
    block M (singleEntry U a c) (fullPair U a c) i) ≤ r

include cm in
lemma center_price (i : Fin n) : ‖(C i).centerSeries‖ ≤ w₁ := by
  have g (a c : Color) : ‖(C i).source a c‖ ≤ w₁ := (boundNorm _ _).trans (cm i a c)
  rw [Chart.centerSeries,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := (norm_add_le _ _).trans (add_le_add (g 0 0) (g 1 1))
  linarith only [h]

include cm rt hy

theorem tariff2 (s : Scale l m H) (ε δ : ℝ) (ty : y ≤ 1) (i : Fin n) :
    rateBill hσ (inSite (locate ∘ q)) (families (packed C a c) (Parcel.list T y) y)
      (labels _) q s ε δ i ≤ price2 s δ * ε^2 * w₁ := by
  refine (rateBound C a c (locate ∘ q) hσ q _ s ε δ i hy.le ty).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (joint_tariff hσ q a c cm hy rt s i) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  unfold price2
  ring

theorem tariff4 (hd : 0 < δ) (hp : 0 ≤ ρ)
    (g : Charge C a c hσ q (Parcel.list T y) s ε δ ρ U Z) :
    Calculated q a c U Z hσ (price4 s δ ρ * ε^4 * w₁) := by
  intro i
  rw [deposit,← cut_touch]
  refine (g i).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (joint_tariff hσ q a c cm hy rt s i)
      (fourthScale_nn hd hp))
    (mul_le_mul_of_nonneg_left (center_price hσ q cm i)
      (mul_nonneg zero_le_two (fee_nonneg s hd)))) (by positivity : 0 ≤ ε^4)).trans_eq ?_
  unfold price4
  ring

#print axioms center_price
#print axioms tariff2
#print axioms tariff4
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

