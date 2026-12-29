import LevelVaryClassical
/-!
# One deterministic competitor implies the full patch comparison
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
variable {L : Finset (Site M × Axis)}
variable {u v : Space M} {δ q : ℝ} {F : Field M → ℝ} {G : Dens M}
  {P : Plan l 1} {n m : ℕ}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
open YMCS.Contour
variable {J t ρ z s p w b : ℝ} {k : ℕ} {I : Laws M} {D : Field M → ℝ}
variable {S : Set (Field M)} {ht : 0 < t} {b' : ℝ}

/-- The patch depends only on the location of a maximum. There is no law,
product neighborhood, or pointwise integral estimate in this condition. -/
def OneMove (S : Set (Field M)) (m : ℕ) (h q : ℝ) (D : Field M → ℝ) :=
  ∀ e : Site M × Axis, ∃ L : Finset (Site M × Axis), L.card ≤ m ∧
    ∀ U ∈ S ∩ Patch.top e, ∃ (W : Field M) (g : Frames M) (u v : Space M),
      ‖u‖ ≤ h ∧ lift u = rotate g U ∧ ‖v‖ ≤ h/2 ∧ lift v = rotate g W ∧
      (∀ i ∉ L, W i = U i) ∧ D W + 2*q ≤ D U

theorem OneMove.descent (move : OneMove S m h q D) (bill : Bill P h m z q)
    (pure : PureChart P h D) (part : RealChart ht J ρ h β k I D)
    (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2) :
    Patch.Descent S I m z β k q (changeCost m t J) := by
  refine ⟨D,remainderAt β I D,?_⟩
  intro e
  obtain ⟨L,n₀,win⟩ := move e
  refine ⟨L,n₀,?_⟩
  intro U peak _
  obtain ⟨W,g,u,v,hu,gu,hv,gv,fixed,less⟩ := win U peak
  obtain ⟨H,c,pay,x⟩ := part
  refine ⟨(x U g u hu gu).1,W,?_⟩
  intro V off near
  obtain ⟨low,w₀,hw,gw,stay⟩ := bill.changes pure n₀ hv gv fixed off near
  refine ⟨(x V g w₀ hw gw).1,by linarith only [(le_abs_self _).trans low,less],?_⟩
  refine RealChart.changes (ht:=ht) (J:=J) ⟨H,c,pay,x⟩ hJ hy room n₀ hu hw gu gw ?_
  intro i hi
  have eq : rotate g U i = rotate g V i := by unfold rotate; rw [off i hi]
  rw [← gu,← gw] at eq
  simpa only [show ∀ a : Space M, Angular.get (lift a i) = a i from
    fun a => congrFun (inverse_coords a) i] using congrArg Angular.get eq

#print axioms OneMove.descent

end YMCS.Level.PureGuard
