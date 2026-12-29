import MassReady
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

open Forest.Coupling
variable {m : ℕ+} {B γ A : ℝ}

def copies (l m : ℕ+) (j : ℕ) (M : Shape) :=
  count M / (((l.val:ℝ)^j)^3 * count (doubled m))

lemma copies_pos (l m : ℕ+) (j : ℕ) (M : Shape) : 0 < copies l m j M :=
  div_pos (Forest.count_pos _) (mul_pos (by positivity) (Forest.count_pos _))

lemma copies_size (l m : ℕ+) (j : ℕ) (M : Shape) (B : ℝ) :
    copies l m j M * (count (doubled m)/B^3) =
      count M / (B*l.val^j)^3 := by
  unfold copies
  rw [mul_pow]
  have := Forest.count_pos (doubled m)
  by_cases h : B = 0
  · simp [h]
  field_simp

lemma input_full (l m : ℕ+) (n : ℕ) :
    Full (l.val^n*m.val) (inputGrid l n (doubled m)) := by
  intro i
  rw [input_size]
  change l.val^n*(2*m.val) = _
  ring

lemma input_half (l m : ℕ+) (n : ℕ) :
    Half (l.val^n*m.val) (inputGrid l n (halved m)) := by
  intro i
  rw [input_size,halved]
  split
  · rfl
  · change l.val^n*(2*m.val) = _
    ring

lemma ratio_input (l m : ℕ+) (n j : ℕ) (M : Shape) :
    count (inputGrid l n M) / count (inputGrid l (n+j) (doubled m)) =
      copies l m j M := by
  rw [input_count,input_count,copies,pow_add,mul_pow,mul_assoc,
    mul_div_mul_left _ _ (by positivity)]

theorem source_pressure (k : ℤ) (n j : ℕ) (b : 0 < B)
    (t : Tall (2*(l.val^j*m.val)) M) :
    let W := source l k (doubled m) B (n+j)
    let U := source l k (halved m) B (n+j)
    let Y := source l k M (B*l.val^j) n
    Pressure W Y (copies l m j M) (2*log ‖U.trace‖-log ‖W.trace‖) := by
  have t₀ : Tall (2*(l.val^(n+j)*m.val)) (inputGrid l n M) := by
    intro i
    rw [input_size,pow_add,mul_assoc,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (t i)
  have c : 0 ≤ B*l.val^(n+j) := by positivity
  have f := input_full l m (n+j)
  have d := input_half l m (n+j)
  have h : 0 < l.val^(n+j)*m.val := by positivity
  obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [e] at t₀ f d
  have s := Bridge.Chart.wilson_pressure c k f d t₀
  rw [ratio_input,Bridge.Chart.surplusA] at s
  dsimp only [source]
  rw [show B*l.val^j*l.val^n = B*(l.val:ℝ)^(n+j) by rw [pow_add]; ring,
    Bridge.Chart.signed_norm c,Bridge.Chart.signed_norm c]
  exact s

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
