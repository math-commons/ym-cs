import LevelVaryCorrection
/-!
# Uniform stability of an improving pure configuration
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

def PureChart (P : Plan l 1) (h : ℝ) (D : Field M → ℝ) :=
  ∃ H : Dens M, pays P.core.rate.le P.L H ∧
    ∀ (U : Field M) (g : Frames M) (u : Space M), ‖u‖ ≤ h → lift u = rotate g U →
      chartSum P.y H u = (D U : ℂ)

theorem Bill.changes (bill : Bill P h m z q) (c : PureChart P h D)
    (n₀ : L.card ≤ m) (hu : ‖u‖ ≤ h/2) (hw : lift u = rotate g W) (fixed : ∀ i ∉ L, W i = U i)
    (off : ∀ i ∉ L, V i = U i) (near : ∀ i ∈ L, defect (V i * (W i)⁻¹) ≤ z^2) :
    |D V - D W| ≤ q ∧ ∃ v : Space M, ‖v‖ ≤ h ∧ lift v = rotate g V ∧ ∀ i ∉ L, v i = u i := by
  obtain ⟨ε,he,paid,room⟩ := bill.fit
  obtain ⟨v,hv,e,d,f⟩ := room hu hw fixed V off near
  refine ⟨?_,v,hv,e,f⟩
  obtain ⟨H,t₀,x⟩ := c
  have u₀ : ‖u‖ ≤ h := hu.trans (half_le_self (by linarith [norm_nonneg u]))
  have k₀ := (chart_change P.core.rate P.core.cost P.core.width t₀ he.le (hv.trans bill.deep)
    (u₀.trans bill.deep) d f n₀).trans paid
  rwa [x V g v hv e,x W g u u₀ hw,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at k₀

theorem RealChart.changes {ht : 0 < t} (c : RealChart ht J ρ h β k I D)
    (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2) (n₀ : L.card ≤ m)
    (hu : ‖u‖ ≤ h) (hv : ‖v‖ ≤ h) (e : lift u = rotate g U) (f : lift v = rotate g V)
    (off : ∀ i ∉ L, u i = v i) :
    remainderAt β I D U ≤ remainderAt β I D V + changeCost m t J * k := by
  obtain ⟨H,c₀,b₀,y₀⟩ := c
  rw [(y₀ U g u hu e).2,(y₀ V g v hv f).2,add_assoc,add_le_add_iff_left,← sub_le_iff_le_add']
  have a₀ : ‖u-v‖ ≤ 1 * ρ := by linarith only [hu,hv,room,norm_sub_le u v]
  have b₁ := chart_change ht (by positivity) hy b₀ zero_le_one (hu.trans room)
    (hv.trans room) a₀ off n₀
  exact (Complex.re_le_norm (chartSum ρ H u - chartSum ρ H v)).trans
    (b₁.trans_eq (by unfold changeCost; ring))

#print axioms Bill.changes
#print axioms RealChart.changes

end YMCS.Level.PureGuard
