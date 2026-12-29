import LevelJointNested
/-!
# Input energy under the larger cap relative to variation on the smaller cap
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

namespace Joint
open Metric ZeroFree
variable {R B v θ price : ℝ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m b₀ : X → ℝ}
variable {m₀ : Field M → ℝ} {φ : Field M → Field (fine l M) → ℝ}
variable {δ p w r₀ ρ₁ : ℝ} {d : ℕ} {U₁ : Field (fine l M)}
variable {I₁ : Laws (fine l M)} {ψ : Field (fine l M) → ℝ} {a₀ b₁ : ℝ}
variable {κ C₁ D₁ S : ℝ}
lemma cap_nn (I : Laws M) (s : ℝ) : ∀ U, 0 ≤ cappedWeight s I U :=
  fun _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

lemma cap_int (I : Laws M) (s : ℝ) : Integrable (cappedWeight s I) (prior M) :=
  I.ia.norm.indicator (borel _ _)

theorem cross (e : Forest.LinkBall (cappedWeight S I) β C₁ (κ+2*c^2))
    (hr : 0 < r) (sub : r ≤ S) (hb : 1 ≤ β) (cap : 16 ≤ r*β)
    (wide : Forest.Wide M) (a₁ : Forest.Prices c D₁) (inv : Slice.Admitted I.a) :
    Integrable (Forest.tilted (cappedWeight S I) κ β) (prior M) ∧
    (∫ U, Forest.tilted (cappedWeight S I) κ β U ∂prior M) ≤
      exp (treePrice M β C₁ 0 D₁) * ∫ U in Noise.region M r, ‖I.a U‖ ∂prior M := by
  have b₀ : β = (√β)^2 := (sq_sqrt (zero_le_one.trans hb)).symm
  have ht₀ : 1 ≤ √β := one_le_sqrt.mpr hb
  have d₀ := narrower e hr sub (zero_lt_one.trans_le hb) cap
  have low := d₀.lower wide a₁ ht₀ b₀ (cap_nn _ _) (cap_int _ _) (cap_frames inv r)
  have up := e.roof.upper wide a₁ ht₀ b₀ (cap_nn _ _) (cap_int _ _)
  have k₀ := unmatched (C := C₁) (d := 0) M a₁.price b₀
  have eq : cappedWeight S I 1 = cappedWeight r I 1 := by
    rw [cappedWeight,cappedWeight,Set.indicator_of_mem (vacuum_in M (hr.le.trans sub)),
      Set.indicator_of_mem (vacuum_in M hr.le)]
  rw [← integral_indicator (borel M r)]
  refine ⟨up.1,up.2.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr k₀) (cap_nn I S 1)).trans ?_)⟩
  rw [exp_add,← mul_assoc,mul_comm _ (exp (treePrice M β C₁ 0 D₁)),eq]
  exact mul_le_mul_of_nonneg_left low (exp_pos _).le

#print axioms cross

end Joint

end YMCS.Level.PureGuard
