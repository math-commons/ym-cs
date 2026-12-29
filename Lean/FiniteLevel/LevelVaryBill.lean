import LevelVaryMove
/-!
# Select neighborhood and per-level charge before selecting any physical grid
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

def changeCost (m : ℕ) (t J : ℝ) := 2 * (m * Mixed.volume t) * J

lemma changeCost_nn (m : ℕ) (ht : 0 < t) (hj : 0 ≤ J) : 0 ≤ changeCost m t J :=
  mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Mixed.volume_nonneg ht))) hj

theorem chart_change (hr : 0 < r) (hK : 0 ≤ K) (hy : 0 < y) (paid : pays hr.le K G)
    (he : 0 ≤ ε) (hu : ‖u‖ ≤ y/2) (hv : ‖v‖ ≤ y/2) (hd : ‖u-v‖ ≤ ε*y)
    (off : ∀ i ∉ L, u i = v i) (n₀ : L.card ≤ m) :
    ‖chartSum y G u - chartSum y G v‖ ≤ ε * changeCost m r K := by
  refine (chart_bound hr hK hy paid he hu hv hd off).trans ?_
  calc
    _ ≤ 2 * ε * (m * Mixed.volume r) * K := by
      have v₀ := Mixed.volume_nonneg hr
      gcongr
    _ = _ := by unfold changeCost; ring

structure Bill (P : Plan l 1) (h : ℝ) (m : ℕ) (z q : ℝ) : Prop where
  deep : h ≤ P.y/2
  pos : 0 < z
  unit : z ≤ 1
  fit : ∃ ε, 0 < ε ∧ ε * changeCost m P.s P.L ≤ q ∧ RoomFor h P.y ε z

theorem Interior.bill (f : Interior P a h) (deep : h ≤ P.y/2) (m : ℕ) (hq : 0 < q) :
    ∃ z, Bill P h m z q := by
  let C := changeCost m P.s P.L
  have c : 0 ≤ C := changeCost_nn m P.core.rate P.core.cost
  have he : 0 < q/(C+1) := by positivity
  obtain ⟨z,p₀,r₀,m₀⟩ := f.sparse he
  refine ⟨z,deep,p₀,r₀,_,he,?_,m₀⟩
  exact (mul_le_mul_of_nonneg_left (show C ≤ C+1 by linarith) he.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

#print axioms chart_change
#print axioms Interior.bill

end YMCS.Level.PureGuard
