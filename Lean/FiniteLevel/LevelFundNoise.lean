import LevelJointStep
/-!
# A fixed per-site cost for weakening the mismatch heat kernel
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
lemma embeds (l : ℕ+) (M : Shape) : Forest.count M ≤ Forest.count (fine l M) := by
  have inj : Function.Injective (Cells.start l (M:=M)) :=
    Function.LeftInverse.injective (g:=Cells.parent l M) (fun x => Cells.parent_start x)
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ inj)

lemma at_least (M : Shape) : 1 ≤ Forest.count M := by
  unfold Forest.count
  exact_mod_cast (Fintype.card_pos (α:=Site M))

theorem noise_cost :
    ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ+, ∀ M : Shape, ∀ t, 1 ≤ t →
      4 * ratioPrice M t ≤ exp (D * Forest.count (fine l M)) := by
  obtain ⟨C₀,p,e⟩ := uniform_noise
  refine ⟨4 + 3*C₀,by positivity,?_⟩
  intro l M t h₀
  have q : normal (t/2)/normal t ≤ exp C₀ :=
    (e _ h₀).trans (by linarith only [Real.add_one_le_exp C₀])
  have a₁ := pow_le_pow_left₀ (div_pos (normal_pos _) (normal_pos _)).le q
    (Fintype.card (Site M × Axis))
  rw [← exp_nat_mul,count_link] at a₁
  refine (mul_le_mul (by linarith only [Real.add_one_le_exp 4] : (4:ℝ) ≤ exp 4) a₁
    (ratio_pos M t).le (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [at_least (fine l M),mul_le_mul_of_nonneg_right (embeds l M) p.le]

#print axioms embeds
#print axioms noise_cost

end Joint

end YMCS.Level.PureGuard
