import LevelFlowData
/-!
# A single fixed-chart estimate supplies the stationary hypotheses at all depths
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

def FieldData (D : Field M → ℝ) (K c r J : ℝ) :=
  ∃ T paths, CurrentData T paths D K c r J

def StationaryData (P : Plan l 1) (K c : ℝ) :=
  ∃ r J, 0 < r ∧ 0 ≤ J ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
      P.Has n M β C A G → FieldData (actionAt P n β A G) K c r J

theorem StationaryData.estimates (z : StationaryData P K c) (hk : 0 ≤ K) (b : ℝ) :
    StationaryEstimates P b K c := by
  obtain ⟨r,J,hp,hj,all⟩ := z
  intro L B C₀ hl _ _
  let m := stencilCost b B C₀
  obtain ⟨hm,bb,b₁,c₁⟩ := stencil_bounds b B C₀
  obtain ⟨h₀,hp₀,fine⟩ := data_small hp m
  refine ⟨localCost K J m L,responseCost K J m,h₀,hp₀,?_⟩
  intro M β C A G n old h hh small _ U o i cap link _
  obtain ⟨T,paths,f⟩ := all old
  obtain ⟨hs,sm,room⟩ := fine h hh small
  have e := f.symmetric.units hh
  have mp : 0 < m := zero_lt_one.trans_le hm
  have p₁ : 0 < m*h := by positivity
  have a₀ := link_chart link cap hh hm bb
  have c₀ := f.first.compares (h:=h) (blank_chart M _ p₁.le) o hh hs
    (zero_le_one.trans hl) mp sm room b₁ c₁ hk hj f.matched e
  have u := f.first.compares a₀ o hh hs (zero_le_one.trans hl) mp sm room b₁ c₁ hk hj f.matched e
  refine ⟨T,paths,e,f.matched,f.positive.units hh,c₀,u,?_⟩
  exact f.first.response a₀ cap o L hh hs hm (by linarith only [room,p₁]) hk f.matched

#print axioms StationaryData.estimates

end YMCS.Level.PureGuard
