import MassStretch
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

lemma scale_choice {T : ℝ} (hl : 2 ≤ l.val) (f : T ≤ F)
    (b : 0 < T) (s : 2*(m.val:ℝ) ≤ a*T) (ha : 0 < a)
    (h : WindowSize a V F M) :
    ∃ j : ℕ, ∃ B : ℝ, T ≤ B ∧ B ≤ T*l.val ∧ F = B*l.val^j ∧
      Tall (2*(l.val^j*m.val)) M := by
  obtain ⟨j,u,v⟩ := exists_nat_pow_near (x := F/T) ((one_le_div b).mpr f)
    (by exact_mod_cast hl : (1:ℝ) < l.val)
  let B := F/(l.val:ℝ)^j
  have e : F = B*l.val^j := (div_mul_cancel₀ _ (by positivity)).symm
  have g : T ≤ B := (le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ b).mp u)
  refine ⟨j,B,g,?_,e,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    have r := (div_lt_iff₀ b).mp v
    rw [pow_succ] at r
    linarith only [r]
  · intro i
    have w := (h.1 i)
    rw [e] at w
    have t₀ : 2*((l.val:ℝ)^j*m.val) ≤ (M i).val := by
      linarith only [w,mul_le_mul_of_nonneg_right
        (s.trans (mul_le_mul_of_nonneg_left g ha.le))
        (show (0:ℝ) ≤ (l.val:ℝ)^j by positivity)]
    exact_mod_cast t₀

lemma copies_bound (l m : ℕ+) {T : ℝ} {j : ℕ} (b : 0 < B) (v : 0 < V) (u : B ≤ T)
    (s : WindowSize a V (B*l.val^j) M) :
    copies l m j M ≤ V*T^3/count (doubled m) := by
  have e := copies_size l m j M B
  have q := (div_le_iff₀ (by positivity : 0 < (B*l.val^j)^3)).mpr s.2
  rw [← e,← mul_div_assoc,div_le_iff₀ (by positivity)] at q
  exact (le_div_iff₀ (Forest.count_pos _)).mpr (q.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le u 3) v.le))

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
