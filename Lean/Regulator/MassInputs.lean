import MassAnchor
import MassPressure
import CellResult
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

lemma input_size (l : ℕ+) (n : ℕ) (M : Shape) (i : Axis) :
    (inputGrid l n M i).val = l.val^n * (M i).val := by
  induction n with
  | zero => simp [inputGrid]
  | succ n ih =>
    have e : inputGrid l (n+1) M = fine l (inputGrid l n M) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    change l.val*(inputGrid l n M i).val = _
    rw [ih,pow_succ',mul_assoc]

lemma input_count (l : ℕ+) (n : ℕ) (M : Shape) :
    count (inputGrid l n M) = ((l.val:ℝ)^n)^3 * count M := by
  simp only [Bridge.Chart.count_three,input_size,Nat.cast_mul,Nat.cast_pow]
  ring

lemma input_log (a : p.Sample m.val n B) :
    log a.W.reference = log (source l k a.last B n).reference := by
  have e : a.initial = inputGrid l n a.last := by
    funext i
    apply PNat.eq
    rw [original_size a.history,input_size]
  rw [original_law a.history,e,source]

lemma reference_log {N : Shape} {W : Laws N} (h : W.positive) :
    log W.reference = (log W.zE + log W.zP)/2 := by
  rw [Laws.reference,Real.log_sqrt (mul_nonneg h.1.le h.2.le),log_mul h.1.ne' h.2.ne']

lemma center_both (a : p.Sample m.val n B) (u : Forest.Prices p.c₀ D)
    (b : 1 ≤ B) (h : Forest.FaceRound l τ p.r₀ p.r₀ k m.val n γ B)
    (q : count a.last * exp (-(24*γ*B)) ≤ 1/2) :
    Forest.CenterRange a.last B p.C D a.W.zE (a.Y.e 1) ∧
    Forest.CenterRange a.last B p.C D a.W.zP (a.Y.p 1) := by
  obtain ⟨g,w,_⟩ := a.history.original
  apply a.links.calibrate u b p.power.le a.history.process g w (h a.history a.size).1
  rwa [Forest.exp_lost]

def positiveCost (l : ℕ+) (k : ℤ) (m : ℕ+) (B : ℝ) (n : ℕ) :=
  2*log (source l k (halved m) B n).reference -
    log (source l k (doubled m) B n).reference

lemma pair_cost (z : Boxes p m B n) (u : Forest.Prices p.c₀ D)
    (b : 1 ≤ B) (h : Forest.FaceRound l τ p.r₀ p.r₀ k m.val n γ B)
    (q : count (doubled m) * exp (-(24*γ*B)) ≤ 1/2) (c : Centers z A) :
    positiveCost l k m B n ≤ Forest.heatPrice (count (doubled m)) p.C D A B := by
  have f := center_both (m := m) z.full u b h (by rwa [z.cube])
  have d : count z.half.last ≤ count (doubled m) := by
    rw [z.slab,ratio_double]; linarith only [Forest.count_pos (halved m)]
  have x := center_both (m := m) z.half u b h
    ((mul_le_mul_of_nonneg_right d (exp_pos _).le).trans q)
  have v : count z.full.last ≤ count (doubled m) := by rw [z.cube]
  have e := Forest.heat_comparison f.1 x.1 p.cost u.price (zero_lt_one.trans_le b)
    z.ratio v c.1
  have y := Forest.heat_comparison f.2 x.2 p.cost u.price (zero_lt_one.trans_le b)
    z.ratio v c.2
  rw [positiveCost,← z.cube,← z.slab,← input_log (m := m) z.half,
    ← input_log (m := m) z.full,reference_log z.half.history.original.2.1,
    reference_log z.full.history.original.2.1,congrArg Forest.count z.cube]
  linarith only [e,y]

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
