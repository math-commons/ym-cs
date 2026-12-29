import LevelFlowUniform
import PeakTestPositive
/-!
# Uniform compression from the already established stationary coercivity theorem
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

def Stencil (D : Field M → ℝ) (K r J : ℝ) :=
  ∃ T paths, SymmetricForm (M:=M) T 1 ∧ YMCS.Peak.Lattice.Matched T paths K ∧ CurrentEstimate paths D r J

def StationaryStencil (P : Plan l 1) (K : ℝ) :=
  ∃ r J, 0 < r ∧ 0 ≤ J ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
      P.Has n M β C A G → Stencil (actionAt P n β A G) K r J

theorem Coercive.floor (z : Coercive P t c) (ht : 0 < t)
    (old : P.Has n M β C A G) :
    ∃ d, 0 < d ∧ ChartFloor (actionAt P n β A G) d c := by
  obtain ⟨d,hd,k⟩ := from_link ht
  refine ⟨d/2,by positivity,?_⟩
  intro U hu
  have a : Small d U := fun e => (hu.links e).trans_lt (by linarith)
  obtain ⟨eq,b⟩ := z old
  rw [eq,sub_zero]
  exact b U ⟨1,Vacuum.coord U,(k a).1.le,by rw [neutral]; exact (k a).2.1⟩

theorem StationaryStencil.data (z : StationaryStencil P K)
    (hk : 0 ≤ K) (hl : 2 ≤ l.val) (sm : Gentle l 1) :
    ∃ c, 0 < c ∧ StationaryData P K c := by
  obtain ⟨r,J,hr,hj,all⟩ := z
  obtain ⟨t,c,ht,hc,low⟩ := P.coercive hl sm
  refine ⟨c,hc,r,J,hr,hj,?_⟩
  intro M β C A G n old
  obtain ⟨T,paths,sym,a,f⟩ := all old
  obtain ⟨d,hd,w⟩ := Coercive.floor (low t le_rfl) ht old
  exact ⟨T,paths,sym,a,f.positive hr w hd hc.le hk a sym,f⟩

#print axioms Coercive.floor
#print axioms StationaryStencil.data

end YMCS.Level.PureGuard
