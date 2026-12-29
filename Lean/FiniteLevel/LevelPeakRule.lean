import LevelPeakOrbit
/-!
# One peak rule in a small-link frame and a common chart for both configurations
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

def FrameRule (M : Shape) (b L h₀ : ℝ) :=
  ∀ h, 0 < h → h ≤ h₀ → Wide M h L → ∀ U : Field M, Cap U h →
    ∃ g : Frames M, LinkCap (rotate g U) h b

def PeakRule (D : Field M → ℝ) (b L B h₀ : ℝ) :=
  ∀ h, 0 < h → h ≤ h₀ → Wide M h L → ∀ (U : Field M) (o : Site M) (i : Axis),
    Cap U h → LinkCap U h b → Attains U h o i →
    ∃ V C₀, Edit o h L B C₀ U V ∧ D V + h^8 ≤ D U

def AngleRoom (B t h₀ : ℝ) :=
  ∀ {M : Shape} {h : ℝ}, 0 < h → h ≤ h₀ → ∀ V : Field M, LinkCap V h B →
    ‖Vacuum.coord V‖ ≤ t ∧ lift (Vacuum.coord V) = V

theorem angle_room (ht : 0 < t) (B : ℝ) :
    ∃ h₀, 0 < h₀ ∧ AngleRoom B t h₀ := by
  obtain ⟨d,hd,k⟩ := from_link ht
  refine ⟨smallRatio d B,smallRatio_pos hd _,?_⟩
  intro M h hh sm V link
  have z := smallRatio_pay hh sm
  have p : Small d V := by
    rintro ⟨x,i⟩
    exact (link x i).trans_lt (by linarith)
  exact ⟨(k p).1.le,(k p).2.1⟩

lemma patch_off {o : Site M}
    (p : Edit o h L B C₀ (rotate g U) V)
    (hd : d ≤ h) (e : Site M × Axis) (he : e ∉ peakSites o d L) :
    rotate g⁻¹ V e = U e := by
  have z : rotate g⁻¹ V e = rotate g⁻¹ (rotate g U) e := by
    have eq : V e = rotate g U e := peak_fixed p hd e he
    unfold rotate at eq ⊢
    rw [eq]
  rwa [rotate_both,inv_mul_cancel,neutral] at z

#print axioms angle_room
#print axioms patch_off

end YMCS.Level.PureGuard
