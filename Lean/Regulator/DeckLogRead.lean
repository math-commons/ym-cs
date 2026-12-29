import DeckLogPower
import WhiteningReadback
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


open YMCS.SpectralRows YMCS.HighForm

variable (sp : Spectral B t m Λ D q hr Z)
  (pp : 0 < Λ) (nn : 0 ≤ D) (qq : 0 ≤ q)
  (v : Value (AngleSlot M →₀ ℕ)) (O : Op l M)
include sp pp nn qq in
theorem read_wide_log
    (e : YMCS.Jacobian.read v Z = mat O)
    (b : O.IsSymmetric) (k : Bounds O (Λ*(1-q)) (Λ*(1+q))) :
    YMCS.Jacobian.read v (logMat Λ Z) =
      mat (Real.log Λ • (LinearMap.id : Op l M) - applyReal b Real.log) := by
  ext i j : 2
  have g := read_sum i j v (log_sum hr nn qq sp.upper sp.series).1
  have d := (componentCL i.1 i.2).hasSum (log_expansion b k pp sp.upper (pulse j.1 j.2))
  simp only [read_scaled,read_power,read_argument O v e] at g
  refine g.unique ?_
  convert! d using 1
  funext n
  rw [← mat_power,← mat_scaled]
  rfl

lemma weighted_entry {L : ℝ} (h : KernelRows.Rows (geo l M hr) Z L) (i j : Slot l M) :
    Real.exp (r₁*dist (loc i) (loc j)) * ‖YMCS.Jacobian.read v Z i j‖ ≤ L := by
  refine le_trans ?_ ((single_le_sum (f := fun k =>
    cost ((geo l M hr).edge i k) (Z i k)) (fun _ _ => SpatialCost.nonneg _ _)
      (mem_univ j)).trans (h i))
  have p := Real.exp_pos (r₁*dist (loc i) (loc j))
  refine (mul_le_mul_of_nonneg_left (Evaluation.contract v (Z i j)) p.le).trans ?_
  have a := (reconstruct (Z i j)).const_smul (Real.exp (r₁*dist (loc i) (loc j)))
  rw [← Real.norm_of_nonneg p.le,← norm_smul,← a.tsum_eq]
  refine tsum_of_norm_bounded (SpatialCost.converges ((geo l M hr).edge i j) (Z i j)).hasSum ?_
  intro k
  rw [norm_smul,Real.norm_of_nonneg p.le,norm_atom]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem (s := positions loc (rawMark l M) i j k)
      (Set.toFinite _).isBounded (Or.inl rfl) (Or.inr (Or.inl rfl))) hr)) (norm_nonneg _)

end
end YMCS.Torus.Vacuum.Slice.Continuation
