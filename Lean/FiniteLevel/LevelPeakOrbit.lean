import LevelPeakBand
import LevelPeakSites
/-!
# Transport of the maximizing plaquette and a localized improvement between frames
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

def OrbitLaw (D : Field M → ℝ) :=
  ∀ g U, D (rotate g U) = D U

lemma orbit_law (hF : Slice.Matches F q) (β : ℝ) : OrbitLaw (orbitValue q β F) := by
  intro g U
  by_cases p : ∃ f : Frames M, Small q (rotate f U)
  · obtain ⟨f,k⟩ := p
    have z : rotate (f*g⁻¹) (rotate g U) = rotate f U := by
      rw [rotate_both,inv_mul_cancel_right]
    rw [read_orbit hF (z.symm ▸ k : Small q (rotate (f*g⁻¹) (rotate g U))),z,read_orbit hF k]
  have e : ¬ ∃ f : Frames M, Small q (rotate f (rotate g U)) := by
    rintro ⟨f,k⟩
    rw [rotate_both] at k
    exact p ⟨_,k⟩
  rw [orbitValue,dif_neg e,orbitValue,dif_neg p]

theorem actionAt_law (old : P.Has n M β C A G) : OrbitLaw (actionAt P n β A G) :=
  orbit_law (fixed_pairs P.core old) β

lemma cap_frame (g : Frames M) (U : Field M) (x : Site M) (i j : Axis) :
    op.d (Torus.face (rotate g U) x i j) 1 = op.d (Torus.face U x i j) 1 := by
  have eq : Torus.face (rotate g U) x i j =
      g x * Torus.face U x i j * (g x)⁻¹ := face_rotated _ _ _ _ _
  rw [eq,← op.right (g x) _ 1,mul_assoc,inv_mul_cancel,mul_one,one_mul]
  simpa using op.left (g x) (Torus.face U x i j) 1

theorem frame_peak (g : Frames M) (cap : Cap U h) (top : Attains U h o i) :
    Cap (rotate g U) h ∧ Attains (rotate g U) h o i :=
  ⟨fun x i j => (cap_frame g U x i j).trans_le (cap x i j),
    (cap_frame g U o _ _).trans top⟩

#print axioms actionAt_law
#print axioms frame_peak

end YMCS.Level.PureGuard
