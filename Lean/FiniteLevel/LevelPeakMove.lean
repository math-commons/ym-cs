import LevelPeakRule
/-!
# The one-move patch criterion with explicit prize and patch size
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

def patchStep (r : ℝ) := min 1 (meshMin r)
def patchPrize (r : ℝ) := (2*r)^2/2

theorem patch_move (hd : OrbitLaw D) (frames : FrameRule M b L h₀)
    (drop : PeakRule D b L B h₀) (room : AngleRoom B (t/2) h₀)
    (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (hl : 1 ≤ L) (hb : b ≤ B)
    (hp : 0 < h₀) (low : 4*u ≤ h₀^2) (wide : Wide M (patchStep r) L) :
    OneMove (bandSet M u r) (peakSize (patchStep r) L) t (patchPrize r) D := by
  have pos : 0 < patchStep r := by unfold patchStep meshMin; positivity
  intro e
  refine ⟨peakSites e.1 _ _,peak_card _ pos ((min_le_left _ _).trans hl),?_⟩
  intro U p
  obtain ⟨h,hh,min₀,high,save,cap,att⟩ := band_scale hr hu p
  have small := (sq_le_sq₀ hh.le hp.le).mp (high.trans low)
  have min₁ : patchStep r ≤ h := (min_le_right _ _).trans min₀
  have periods : Wide M h L :=
    fun i => (wide i).trans (mul_le_mul_of_nonneg_left min₁ (Nat.cast_nonneg _))
  obtain ⟨g,s⟩ := frames h hh small periods U cap
  obtain ⟨a₀,e₀⟩ := frame_peak g cap att
  obtain ⟨V,C₁,ed,gain⟩ := drop h hh small periods _ _ _ a₀ s e₀
  have start : LinkCap (rotate g U) h B :=
    fun x i => (s x i).trans (mul_le_mul_of_nonneg_right hb hh.le)
  obtain ⟨p₁,v₁⟩ := room hh small _ start
  obtain ⟨p₂,v₂⟩ := room hh small _ ed.links
  refine ⟨rotate g⁻¹ V,g,_,_,p₁.trans (half_le_self ht.le),v₁,p₂,?_,
    patch_off ed min₁,?_⟩
  · rwa [rotate_both,mul_inv_cancel,neutral]
  rw [hd] at gain ⊢
  unfold patchPrize
  linarith only [gain,save]

#print axioms patch_move

end YMCS.Level.PureGuard
