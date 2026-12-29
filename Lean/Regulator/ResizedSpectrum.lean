import PowerAllowance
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving
variable {Z : SeriesMat l M} {T₀ : Op l M} {Λ θ L D₀ : ℝ}
variable {ha : 0 ≤ α}

theorem disk_powers (p : 0 < d) (e : d ≤ 1) (hh : 0 < H) (k : 0 ≤ K) (z : 0 ≤ L)
    (q₀ : 0 ≤ θ) (room : roomFor H L K θ d)
    (g : YMCS.KernelRows.Rows (geo l M ha) Z K)
    (f : Propagation.Box (0 : AngleSlot M → ℝ))
    (a : YMCS.Jacobian.read (unitPoint 0 f) Z = mat T₀)
    (u : ∀ n : ℕ, YMCS.KernelRows.Rows (geo l M ha)
      (unitMat (HighForm.Series.step T₀ H)^n) (L*θ^n)) (n : ℕ) :
    YMCS.KernelRows.Rows (geo l M ha) (spectralArg H (expandAt d Z)^n) (L*((θ+1)/2)^n) := by
  have b := YMCS.KernelRows.scale (dilated_rows p.le e g f a) (-H⁻¹)
  rw [abs_neg,abs_of_pos (by positivity)] at b
  have y : 0 ≤ added H K d := by unfold added; positivity
  have id₀ : spectralArg H (expandAt d Z) = unitMat (HighForm.Series.step T₀ H) +
      (-H⁻¹) • (expandAt d Z - unitMat T₀) := by
    rw [Assembly.Moving.unit_step,spectralArg,smul_sub,neg_smul,neg_smul]
    abel
  rw [id₀]
  exact YMCS.KernelRows.mono (YMCS.PowerRows.decay z q₀ y u b n)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show θ+L*added H K d ≤ _ from room) n) z)

lemma scale_box {J : Type} (v : J → ℝ) (h : Propagation.Box v) (p : 0 < d)
    (e : d ≤ 1) : Propagation.Box (d • v) :=
  Degrees.inside v h (by rwa [abs_of_pos p])

lemma read_scaled_matrix {v : AngleSlot M → ℝ} (h : Propagation.Box v)
    (p : 0 < d) (e : d ≤ 1) (Z : SeriesMat l M) :
    YMCS.Jacobian.read (unitPoint v h) (expandAt d Z) =
    YMCS.Jacobian.read (unitPoint (d • v) (scale_box v h p e)) Z := by
  ext i j : 2
  exact (dilate_read p.le e (Z i j) v h).trans (on_ray v _ _ (scale_box v h p e))

lemma radial_at (x : ℝ) (v : AngleSlot M → ℝ) :
    atField (x*d) v = atField x (d • v) := by
  rw [atField,atField,map_smul,smul_smul]

end
end YMCS.Torus.Vacuum.Slice.Continuation
