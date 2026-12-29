import LoopMarkedJetRead
/-!
# Exact quadratic polynomial of the retained jet at physical zero low angles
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
include src row hb W rep ha q₀

lemma root_piece (i : Fin n) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε))
    (d : ℕ) : piece s ε (point M α) (root L F i) d X =
      α i * piece s ε (point M 1) (root L F i) d X := by
  refine homogeneous src (point_disk M ha) (point_disk M (ones n)) ?_ X h d
  intro Y hy
  rw [root_value src row hb W rep ha q₀ i Y hy,
    root_value src row hb W rep (ones n) q₀ i Y hy,Pi.one_apply,one_mul]

lemma other_piece (i j : Fin n) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε))
    (d : ℕ) : piece s ε (point M α) (other L F i j) d X =
      (if j = i then 0 else α j) * piece s ε (point M 1) (root L F j) d X := by
  refine homogeneous src (point_disk M ha) (point_disk M (ones n)) ?_ X h d
  intro Y hy
  rw [other_value src row hb W rep ha q₀ i j Y hy,
    root_value src row hb W rep (ones n) q₀ j Y hy,Pi.one_apply,one_mul]

lemma others (i : Fin n) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε))
    (d : ℕ) : pieces s (other L F i) ε (point M α) d X =
      ∑ j ∈ univ.erase i, α j * piece s ε (point M 1) (root L F j) d X := by
  unfold pieces
  rw [← add_sum_erase _ _ (mem_univ i),other_piece src row hb W rep ha q₀ i i X h d,
    if_pos rfl,zero_mul,zero_add]
  apply sum_congr rfl
  intro j hj
  rw [other_piece src row hb W rep ha q₀ i j X h d,if_neg (mem_erase.mp hj).1]

theorem actual_jet (i : Fin n) :
    localJet (includeLow _ _) (tagged L (Fin n)) F (labels _) s ε δ O i (point M α) =
      jet (single (root L F) s ε δ (point M 1) O)
        (coupling (root L F) s ε δ (point M 1)) i α := by
  have u : point M α ∘ includeLow _ _ = 0 := rfl
  rw [localJet,u]
  exact jet_polynomial src _ (point_disk M (ones n)) _ _ (other L F i) (root L F i)
    (root_piece src row hb W rep ha q₀ i)
    (fun X h => others src row hb W rep ha q₀ i X h 1)

#print axioms root_piece
#print axioms other_piece
#print axioms others
#print axioms actual_jet
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
