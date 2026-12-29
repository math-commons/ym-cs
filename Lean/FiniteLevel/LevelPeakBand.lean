import LevelPeakTop
/-!
# The defect collar fixes the auxiliary spacing and the uniform minimum gain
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
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Peak.Lattice
variable {o x : Site M} {i j : Axis} {e : Site M × Axis}
  {L B C₀ t₀ h₀ m d : ℝ} {S : Set (Field M)}

def bandSet (M : Shape) (u r : ℝ) :=
  Noise.region M ((4*u)^2/2) \ Noise.region M r

def meshMin (r : ℝ) := √(√(2*r))

theorem band_scale (hr : 0 < r) (hu : 0 < u)
    (p : U ∈ bandSet M u r ∩ Patch.top e) :
    ∃ h : ℝ, 0 < h ∧ meshMin r ≤ h ∧ h^2 ≤ 4*u ∧ (2*r)^2 ≤ h^8 ∧
      Cap U h ∧ Attains U h e.1 e.2 := by
  have pp : 0 ≤ height U e := norm_nonneg _
  have upper := p.1.1 e.1 (e.2+1) (e.2+2)
  change SiteCut.mark true e U ≤ _ at upper
  have low : 2*r < height U e ^ 2 := by
    by_contra! z
    apply p.1.2
    intro x i j
    have k : op.d (Torus.face U x i j) 1 ^ 2 = 2 * defect (Torus.face U x i j) :=
      wilson_norm _
    have l₀ : op.d (Torus.face U x i j) 1 ^ 2 ≤ height U e ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (top_height p.2 x i j) 2
    linarith only [k,z,l₀]
  have high : height U e ≤ 4*u :=
    (sq_le_sq₀ pp (by positivity : 0 ≤ 4*u)).mp (by linarith only [height_sq U e,upper])
  have first : √(2*r) ≤ height U e := Real.sqrt_le_iff.mpr ⟨pp,low.le⟩
  have h₁ : meshMin r ≤ √(height U e) := Real.sqrt_le_sqrt first
  have h₀ : 0 < meshMin r := by unfold meshMin; positivity
  have z := Real.sq_sqrt pp
  refine ⟨_,h₀.trans_le h₁,h₁,z.le.trans high,?_,fun x i j =>
    (top_height p.2 x i j).trans z.ge,z.symm⟩
  exact (pow_le_pow_left₀ (by positivity) low.le 2).trans_eq
    (by rw [show √(height U e)^8 = ((√(height U e)^2)^2)^2 by ring,z])

#print axioms band_scale

end YMCS.Level.PureGuard
