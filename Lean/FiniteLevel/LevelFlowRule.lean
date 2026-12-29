import LevelFlowField
/-!
# Uniform peak criterion for a family with first variation and a chart floor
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

theorem peak_from_stencil (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ K) (hj : 0 ≤ J)
    (hb : 0 < b) (hc : 0 < c) :
    ∃ L B h₀, 1 ≤ L ∧ b ≤ B ∧ 0 < h₀ ∧ ∀ {M : Shape} {D : Field M → ℝ},
      ChartFloor D t c → Stencil D K r J → PeakRule D b L B h₀ := by
  obtain ⟨L,B,C₁,wl,bl,cl,work⟩ := local_improvement hk hb hc hc
  obtain ⟨J₁,m,h₁,hp,inputs⟩ := universal_estimates hr hk hj b c wl B C₁
  obtain ⟨h₂,hw,_,drop⟩ := work J₁ m
  obtain ⟨h₃,hx,fine⟩ := data_small ht (stencilCost b B C₁)
  obtain ⟨hm,_,bb,cc⟩ := stencil_bounds b B C₁
  refine ⟨L,B,min h₁ (min h₂ h₃),wl,by linarith,by positivity,?_⟩
  intro M D f z h hh small wide U o i cap link peak
  rw [le_min_iff,le_min_iff] at small
  obtain ⟨T,paths,sy,a,v⟩ := z
  have pos := v.positive hr f ht hc.le hk a sy
  obtain ⟨T₁,paths₁,sy₁,a₁,pos₁,at₀,atU,resp⟩ :=
    inputs ⟨T,paths,sy,a,pos,v⟩ h hh small.1 wide U o i cap link peak
  have floor₀ : LocalFloor o h L B C₁ c D := by
    intro W ed
    have q₀ : 0 < stencilCost b B C₁*h := mul_pos (zero_lt_one.trans_le hm) hh
    obtain ⟨_,_,st⟩ := fine h hh small.2.2
    exact f _ ((ed.chart hh bb cc).grow q₀.le (by linarith))
  obtain ⟨V,ed,gain⟩ := drop h hh small.2.1 M U o i T₁ paths₁ D wide cap link peak
    sy₁ a₁ pos₁ ⟨floor₀,at₀,atU⟩ resp
  exact ⟨V,C₁,ed,gain.le⟩

#print axioms peak_from_stencil

end YMCS.Level.PureGuard
