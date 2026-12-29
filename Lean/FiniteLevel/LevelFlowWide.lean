import LevelFlowVacuum
import PeakWideLink
/-!
# The nonlinear current estimate is only needed on sufficiently wide tori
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

open YMCS.AnalyticHistory

def WideCurrent (P : Plan l 1) :=
  ∃ R J, 0 < R ∧ 0 ≤ J ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
      P.Has n M β C A G → ∀ r, 0 < r → r ≤ R → Wide M r 1 →
        CurrentAt (plaquettePaths C) (actionAt P n β A G) r J

theorem WideCurrent.estimates (z : WideCurrent P) (b : ℝ) (hl₀ : 2 ≤ l.val) (sm₀ : Gentle l 1) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ StationaryEstimates P b K c := by
  obtain ⟨K,hk,match₀⟩ := matched_metric zero_lt_one
  obtain ⟨t,c,ht,hc,low⟩ := P.coercive hl₀ sm₀
  obtain ⟨r,J,hp,hj,all⟩ := z
  refine ⟨K,c,hk,hc,?_⟩
  intro L B C₀ hl _ _
  let m := stencilCost b B C₀
  obtain ⟨hm,bb,b₁,c₁⟩ := stencil_bounds b B C₀
  obtain ⟨h₀,hp₀,fine⟩ := data_small hp m
  refine ⟨localCost K J m L,responseCost K J m,h₀,hp₀,?_⟩
  intro M β C A G n old h hh small wide U o i cap link _
  obtain ⟨sy,matched⟩ := match₀ (data (Route.ends P.hr P.hw old).1).1
  have pos := Coercive.positive (low t le_rfl) ht old
  obtain ⟨hs,sm,room⟩ := fine h hh small
  have e := sy.units hh
  have mp : 0 < m := zero_lt_one.trans_le hm
  have p₁ : 0 < m*h := by positivity
  have big {s : ℝ} (e : h ≤ s) : Wide M s 1 :=
    fun i => (hl.trans (wide i)).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  have u₁ : h ≤ m*h := le_mul_of_one_le_left hh.le hm
  have a₀ := link_chart link cap hh hm bb
  have f := all old _ (by positivity) room (big (by linarith only [p₁,u₁]))
  have g := all old _ p₁ (by linarith only [room,p₁]) (big u₁)
  have c₀ := f.compares (h:=h) (blank_chart M _ p₁.le) o hh hs
    (zero_le_one.trans hl) mp sm b₁ c₁ hk hj matched e
  have u := f.compares a₀ o hh hs (zero_le_one.trans hl) mp sm b₁ c₁ hk hj matched e
  exact ⟨_,_,e,matched,pos.units hh,c₀,u,g.response a₀ cap o L hh hs hm hk matched⟩

#print axioms WideCurrent.estimates

end YMCS.Level.PureGuard
