import LoopMarkedJetTags
/-!
# Root and deleted increments of the true angular lift, slot by slot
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
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)

def root (L : JointLift l M) (F : Fin n → Series (Var (fine l M) n)) (i : Fin n) :=
  subst (rootInput F (labels _) i) (tagged L (Fin n))

def other (L : JointLift l M) (F : Fin n → Series (Var (fine l M) n)) (i j : Fin n) :=
  subst (apart F (labels _) i j) (tagged L (Fin n))

include src row hb rep ha q₀

lemma all_increment (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    increment (tagged L (Fin n)) (highArgument (scaleHigh s) ε X) (point M α) (∑ i, F i) =
      ∑ i, α i * (ψ i (displaced W ε X) - ψ i 1) := by
  have u := tagged_unit (le_refl (rateOut s)) (rate_pos s).le L q₀ row.reads
  rw [increment_sum _ _ _ _ _ u _ _ (high_unit src.source X h) (point_disk M ha)]
  exact sum_congr rfl (fun i _ => change_tag src row hb W rep ha X h i)

theorem root_value (i : Fin n) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    BoundMarks.value s ε X (point M α) (root L F i) =
      α i * (ψ i (displaced W ε X) - ψ i 1) := by
  have u := tagged_unit (le_refl (rateOut s)) (rate_pos s).le L q₀ row.reads
  have c : Coordinated (tagged L (Fin n)) (labels M) (labels (fine l M)) :=
    tagged_coordinated L _
  rw [root,increment_actual _ _ _ _ _ src.source u X h _ (point_disk M ha),rootInput,
    increment_touch _ _ _ _ _ _ _ u c _ _ _ (high_unit src.source X h) (point_disk M ha),
    mask_point,all_increment src row hb W rep ha q₀ X h,
    all_increment src row hb W rep (hide_disk ha i) q₀ X h,← sum_sub_distrib]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  simp

theorem other_value (i j : Fin n) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    BoundMarks.value s ε X (point M α) (other L F i j) =
      (if j = i then 0 else α j) * (ψ j (displaced W ε X) - ψ j 1) := by
  have u := tagged_unit (le_refl (rateOut s)) (rate_pos s).le L q₀ row.reads
  have c : Coordinated (tagged L (Fin n)) (labels M) (labels (fine l M)) :=
    tagged_coordinated L _
  rw [other,increment_actual _ _ _ _ _ src.source u X h _ (point_disk M ha),apart,
    increment_cut _ _ _ _ c,mask_point,change_tag src row hb W rep (hide_disk ha i) X h j]

#print axioms all_increment
#print axioms root_value
#print axioms other_value
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
