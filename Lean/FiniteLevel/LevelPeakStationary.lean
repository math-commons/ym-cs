import LevelPeakEstimates
/-!
# Supplying the floor by the stationary lower theorem before any geometry choice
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
open YMCS.Peak.Shift
variable {L₀ Q : ℝ}

def UniformPeaks (P : Plan l 1) (b L B h₀ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
    P.Has n M β C A G → PeakRule (actionAt P n β A G) b L B h₀

theorem StationaryEstimates.peaks (law : StationaryEstimates P b K c)
    (hb : 0 < b) (hk : 0 ≤ K) (hc : 0 < c)
    (hl : 2 ≤ l.val) (sm : Gentle l 1) :
    ∃ L B h₀, 1 ≤ L ∧ b ≤ B ∧ 0 < h₀ ∧ UniformPeaks P b L B h₀ := by
  obtain ⟨t,q,ht₀,hq,cost⟩ := P.coercive hl sm
  obtain ⟨L,B,C₁,wl,b₁,c₁,work⟩ := local_improvement hk hb hc hq
  obtain ⟨J,m,h₁,hp,inputs⟩ := law L B C₁ wl b₁ c₁
  obtain ⟨h₂,hw,_,drop⟩ := work J m
  obtain ⟨h₃,hx,chart⟩ := angle_room ht₀ B
  refine ⟨L,B,min h₁ (min h₂ h₃),wl,by linarith,by positivity,?_⟩
  intro M β C A G n old h hh small wide U o i cap link peak
  rw [le_min_iff,le_min_iff] at small
  obtain ⟨T,paths,sy,f,pos,at₀,atU,resp⟩ :=
    inputs old h hh small.1 wide U o i cap link peak
  have floor₀ := floor_for (cost t le_rfl) old chart hh small.2.2 o L C₁
  obtain ⟨V,ed,gain⟩ := drop h hh small.2.1 M U o i T paths _ wide cap link peak sy f pos
    ⟨floor₀,at₀,atU⟩ resp
  exact ⟨V,C₁,ed,gain.le⟩

#print axioms StationaryEstimates.peaks

end YMCS.Level.PureGuard
