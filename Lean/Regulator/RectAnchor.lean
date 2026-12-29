import RectTriple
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
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}

def SmallPrefix (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (a F : ℝ) :=
  ∀ {M G H : Shape}, count G = 2*count H →
    SideFloor a F M → SideFloor a F G → SideFloor a F H →
    ∀ {n x y z}, Observed p Q M F n x → Observed p Q G F n y → Observed p Q H F n z →
    |remainder (count M/count G) x y z| ≤ (count M/F^3)/F

lemma PressureWindow.small (s : PressureWindow p Q σ T₀) (r : Along p Q)
    (j : 0 < σ) (q : 0 < a) :
    ∀ᶠ F : ℝ in atTop, SmallPrefix p Q a F := by
  filter_upwards [higher T₀ q,polynomial (show 0 < σ*a/2 by positivity) 1 1,
    polynomial (mul_pos j q) 32 4,eventually_ge_atTop p.B,eventually_gt_atTop (0:ℝ)]
    with F f u v b e M G H t w z y n x d h o c i
  simp only [SideFloor] at w z y
  simp only [one_mul,pow_one,div_mul_eq_mul_div,mul_assoc] at u
  refine (s.three r b f u t (by simpa [SideFloor] using w)
    (by simpa [SideFloor] using z) (by simpa [SideFloor] using y) o c i).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  rw [mul_assoc] at v
  have l := mul_le_mul_of_nonneg_left v (show 0 ≤ (count M/F^3)/F from
    div_nonneg (div_nonneg (Forest.count_pos M).le (by positivity)) e.le)
  refine le_trans (le_of_eq ?_) l
  field_simp

theorem SmallPrefix.apply {d h : ℕ → ℝ}
    (s : SmallPrefix p Q (m.val/T) (B*l.val^j))
    (sh : WindowSize a V (B*l.val^j) M) (t : Tall (2*(l.val^j*m.val)) M)
    (b : 0 < B) (u : B ≤ T)
    (obs : Observed p Q M (B*l.val^j) n x)
    (cube : PathLog p Q (doubled m) B (n+j) d)
    (half : PathLog p Q (halved m) B (n+j) h) :
    |remainder (copies l m j M) x (d n) (h n)| ≤
      (count M/(B*l.val^j)^3)/(B*l.val^j) := by
  obtain ⟨m₀,g₀,h₀⟩ := input_window t b u sh
  have z : copies l m j M = count M / count (inputGrid l j (doubled m)) := by
    rw [copies,input_count]
  rw [z]
  exact s (input_ratio l j m) m₀.1 g₀.1 h₀.1 obs
    ⟨d,cube.end_point.prefix,rfl⟩ ⟨h,half.end_point.prefix,rfl⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
