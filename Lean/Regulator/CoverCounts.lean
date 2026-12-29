import CoverCalibration
import RectCommon
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
variable {Q : ℕ → (ℕ → Level) → Prop} {x : ℕ → ℝ} {m : ℕ+}
  {j i N : ℕ} {γ B C E K μ : ℝ}
variable {G H : Shape} {w T : ℝ}

lemma common_grid (l : ℕ+) (n : ℕ) (M G : Shape) :
    inputGrid l n (Rect.common M G) = Rect.common (inputGrid l n M) (inputGrid l n G) := by
  simp only [inputGrid]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,Rect.common_fine]

lemma input_ratio (l : ℕ+) (j : ℕ) (m : ℕ+) :
    count (inputGrid l j (doubled m)) = 2*count (inputGrid l j (halved m)) := by
  rw [input_count,input_count,ratio_double]
  ring

lemma input_cover (l : ℕ+) (j : ℕ) (m : ℕ+) :
    Rect (inputGrid l j (halved m)) (inputGrid l j (doubled m)) := by
  intro i
  rw [input_half l m j i,input_full l m j i]
  split <;> simp

lemma input_le (t : Tall (2*(l.val^j*m.val)) M) :
    count (inputGrid l j (doubled m)) ≤ count M :=
  Rect.count_mono fun i => by rw [input_full l m j i]; exact t i

lemma input_window (t : Tall (2*(l.val^j*m.val)) M) (b : 0 < B) (u : B ≤ T)
    (h : WindowSize a V (B*l.val^j) M) :
    let δ := (m.val:ℝ)/T
    WindowSize δ (2*V) (B*l.val^j) M ∧
    WindowSize δ (2*V) (B*l.val^j) (inputGrid l j (doubled m)) ∧
    WindowSize δ (2*V) (B*l.val^j) (inputGrid l j (halved m)) := by
  have c : (m.val:ℝ)/T*(B*l.val^j) ≤ ↑(l.val^j*m.val) := by
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (b.trans_le u)]
    linarith only [mul_le_mul_of_nonneg_left u
      (show (0:ℝ) ≤ (m.val:ℝ)*l.val^j by positivity)]
  have q : count M ≤ 2*V*(B*l.val^j)^3 := by linarith only [h.2,Forest.count_pos M]
  have d := (input_le t).trans q
  have lo : l.val^j*m.val ≤ 2*(l.val^j*m.val) := by omega
  refine ⟨⟨fun i => c.trans (by exact_mod_cast lo.trans (t i)),q⟩,
    ⟨fun i => c.trans ?_,d⟩,⟨fun i => c.trans ?_,?_⟩⟩
  · rw [input_full l m j i]; exact_mod_cast lo
  · rw [input_half l m j i]
    split
    · exact le_rfl
    · exact_mod_cast lo
  rw [input_ratio] at d
  linarith only [d,Forest.count_pos (inputGrid l j (halved m))]

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
