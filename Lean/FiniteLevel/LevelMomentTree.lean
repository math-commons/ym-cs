import LevelMomentUpper
/-!
# The small product ball suffices in the integral moment test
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}

theorem link_price {C D κ : ℝ} {F : Field M → ℝ} (wide : Forest.Wide M) (a₁ : Forest.Prices c D)
    (e : Forest.LinkBall F t C (κ+2*c^2))
    (h : 1 ≤ t)
    (p₀ : ∀ U, 0 ≤ F U) (m : Integrable F (prior M)) (g : ∀ k U, F (rotate k U) = F U) :
    Integrable (Forest.tilted F κ t) (prior M) ∧
    (∫ U, Forest.tilted F κ t U ∂prior M) ≤
      exp (treePrice M t C 0 D) * ∫ U, F U ∂prior M := by
  have b₀ : t = (√t)^2 := (sq_sqrt (zero_le_one.trans h)).symm
  have ht₀ : 1 ≤ √t := one_le_sqrt.mpr h
  have low := e.lower wide a₁ ht₀ b₀ p₀ m g
  have up := e.roof.upper wide a₁ ht₀ b₀ p₀ m
  have k := unmatched (C := C) (d := 0) M a₁.price b₀
  refine ⟨up.1,up.2.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr k) (p₀ 1)).trans ?_)⟩
  rw [exp_add,← mul_assoc,mul_comm _ (exp (treePrice M t C 0 D))]
  exact mul_le_mul_of_nonneg_left low (exp_pos _).le

theorem TiltData.link_moment {C D κ : ℝ} {W : Comparison.Window l M} {I : Laws (fine l M)} (f : TiltData l M) (wide : Forest.Wide M) (pr : Forest.Prices c D)
    (e : Forest.LinkBall (cappedOut W I s t) t C (κ+2*c^2))
    (h : 1 ≤ t) (inv : Slice.Admitted I.a)
    (form : ∀ V ∈ Noise.region M s, f.A V = a + energyWeight κ t V)
    (price₀ : a + treePrice M t C 0 D ≤ f.V) :
    f.Moment W I s t := by
  have ht₀ := zero_le_one.trans h
  have nn : ∀ V, 0 ≤ cappedOut W I s t V :=
    fun V => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  obtain ⟨it,tree⟩ := link_price wide pr e h nn (output_integral _ _ ht₀ _)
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

#print axioms link_price
#print axioms TiltData.link_moment

end YMCS.Level.PureGuard
