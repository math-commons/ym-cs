import LevelTiltTree
/-!
# An envelope only on the cap suffices for the physical moment
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}

def cappedOut (W : Comparison.Window l M) (I : Laws (fine l M)) (s t : ℝ) :=
  (Noise.region M s).indicator (outgoing W t I)

theorem output_integral (W : Comparison.Window l M) (I : Laws (fine l M))
    (ht : 0 ≤ t) (s : ℝ) :
    Integrable (cappedOut W I s t) (prior M) :=
  (W.cut.int_apply ht I.ia).norm.indicator (borel _ _)

theorem output_frames (W : Comparison.Window l M) (ht : 0 ≤ t) (a₁ : Slice.Admitted I.a)
    (s : ℝ) (g : Frames M) (V : Field M) :
    cappedOut W I s t (rotate g V) = cappedOut W I s t V := by
  simp [cappedOut,Set.indicator,flat_orbit,outgoing,(W.closed a₁ ht).inv]

theorem TiltData.moment (f : TiltData l M) (wide : Forest.Wide M) (pr : Forest.Prices c D)
    (e : Forest.Envelope (cappedOut W I s t) t s C (κ+2*c^2) a₀)
    (ha : 0 ≤ a₀) (h : 1 ≤ t) (j : 16 ≤ s*t) (inv : Slice.Admitted I.a)
    (form : ∀ V ∈ Noise.region M s, f.A V = a + energyWeight κ t V)
    (price₀ : a + treePrice M t C a₀ D ≤ f.V) :
    f.Moment W I s t := by
  have ht₀ := zero_le_one.trans h
  have nn : ∀ V, 0 ≤ cappedOut W I s t V :=
    fun V => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  obtain ⟨it,tree⟩ := price_tree wide pr e ha h j nn (output_integral _ _ ht₀ _)
    (output_frames _ ht₀ inv _)
  have eq : (Noise.region M s).indicator (fun V => outgoing W t I V * exp (f.A V)) =
      fun V => exp a * Forest.tilted (cappedOut W I s t) κ t V := by
    funext V
    by_cases active : V ∈ Noise.region M s
    · simp only [Set.indicator_of_mem active,form _ active,exp_add,Forest.tilted,cappedOut]
      ring
    simp [cappedOut,Forest.tilted,active]
  constructor
  · rw [← integrable_indicator_iff (borel M s),eq]
    exact it.const_mul _
  rw [← integral_indicator (borel M s),eq,integral_const_mul,
    ← integral_indicator (borel M s)]
  refine (mul_le_mul_of_nonneg_left tree (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr price₀) (integral_nonneg nn)

#print axioms output_frames
#print axioms TiltData.moment

end YMCS.Level.PureGuard
