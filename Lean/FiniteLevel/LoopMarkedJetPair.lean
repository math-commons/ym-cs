import LoopMarkedJetPhysical
/-!
# Aggregate error of incident Casimir coefficients in the signed logarithm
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
open LatticePaths
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      F (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (N : Shape) (i : Fin n) (w : Weight (Var N n →₀ ℕ))
  (u : Fin n → ℂ) (p : ℝ)

lemma choose_some (f : Option (Fin n) → ℂ)
    (h : ∑ a, w.val (key N i a) * ‖f a‖ ≤ p)
    (g : ∀ j, j ≠ i → f (some j) = u j) :
    ∑ j ∈ univ.erase i, w.val (double N i j) * ‖u j‖ ≤ p := by
  let W := fun a => w.val (key N i a) * ‖f a‖
  have k : ∑ a ∈ (univ.erase i).image some, W a ≤ p :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))).trans h
  rw [sum_image (show Function.Injective (@some (Fin n)) from Option.some_injective _).injOn] at k
  refine le_trans (le_of_eq (sum_congr rfl ?_)) k
  intro j hj
  rw [← g j (mem_erase.mp hj).1]
  rfl

lemma choose_none (f : Option (Fin n) → ℂ)
    (h : ∑ a, w.val (key N i a) * ‖f a‖ ≤ p) :
    ‖f none‖ ≤ p :=
  (le_mul_of_one_le_left (norm_nonneg _) (w.unit (key N i none))).trans
    ((single_le_sum (f:=fun a => w.val (key N i a) * ‖f a‖)
      (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)) (mem_univ none)).trans h)

variable (D₁ : Fin n → Leg (fine l M)) (a₁ c₁ : Fin n → Color)

def tests {N : Shape} (D₁ : Fin n → Leg N) (a₁ c₁ : Fin n → Color) :
    Fin n → Field N → ℂ := fun i => (D₁ i).element (a₁ i) (c₁ i)

def lead (ε : ℝ) (i j : Fin n) :=
  ((ε^2 * pairing ((D₁ i).row W) ((D₁ j).row W) : ℝ) : ℂ) *
    casimir (a₁ i) (c₁ i) (a₁ j) (c₁ j)

lemma clipped (i j : Fin n) :
    (D₁ i).tensorLead W (D₁ j) ε δ (a₁ i) (c₁ i) (a₁ j) (c₁ j) =
      (factor (δ/ε) : ℂ) * lead W D₁ a₁ c₁ ε i j := by
  unfold Leg.tensorLead lead
  push_cast
  ring

variable (f : Represents t b F (tests D₁ a₁ c₁))

include src row W hb f hn mv in
theorem off_pair (i : Fin n) :
    ∑ j ∈ univ.erase i, (outgoing (outSite q₀) hσ (anchor i)).val (double M i j) *
      ‖entry (double M i j) Z - (factor (δ/ε) : ℂ) * lead W D₁ a₁ c₁ ε i j‖ ≤
      inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i := by
  refine choose_some _ _ _ _ _ _ (aggregate src row hb W f q₀ hσ anchor H₁ hn i) ?_
  intro j hj
  rw [predicted,if_neg hj,physical_pair src row hb W f mv (D₁ i) (D₁ j) i j
    (a₁ i) (c₁ i) (a₁ j) (c₁ j) q₀ rfl rfl,clipped]
  rfl

#print axioms choose_some
#print axioms choose_none
#print axioms clipped
#print axioms off_pair
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
