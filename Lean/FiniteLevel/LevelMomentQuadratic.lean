import LevelMomentBall
/-!
# Second-order control of a real function in compatible charts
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

def Represents (hr : 0 < r) (K y h : ℝ) (F : Field M → ℝ) :=
  ∃ G : Dens M, ∃ c : ℝ, pays hr.le K G ∧
    ∀ (U : Field M) (g : Frames M) (u : Space M), ‖u‖ ≤ h → lift u = rotate g U →
      F U = c + (chartSum y G u).re

theorem Represents.ball (rep : Represents hr K y h F)
    (b : BallReady β h) (hy : 0 < y) (width : h ≤ y)
    (near : ∀ e, defect (V e) ≤ β⁻¹) :
    β * |F V - F 1| ≤ (4/y)^2 * K * Forest.count M := by
  obtain ⟨G,c,cost,x⟩ := rep
  obtain ⟨hb,hv,z⟩ := b
  let α := 4/√β/y
  have pos : 0 ≤ α := by unfold α; positivity
  have cap : α ≤ 1 := (div_le_one hy).mpr (hv.trans width)
  have app (p : Fin 4) := z near p
  have hn (p : Fin 4) : ‖turnPoint V p‖ ≤ α * y :=
    (app p).1.trans_eq (div_mul_cancel₀ _ hy.ne').symm
  have sum := centered_total (hr:=hr) cost (z:=fun p => divide y (turnPoint V p))
    pos cap (fun p => scaled_bound hy (hn p)) (turnPoint_zero V y)
  have hh : 0 ≤ h := (norm_nonneg _).trans ((app 0).1.trans hv)
  have empty : F 1 = c + (SeriesGradient.total G 0).re := by
    have e := x 1 1 0 (by simpa using hh) (by rw [lift_zero,neutral])
    simpa [chartSum,divide,show unpack (0:Space M) = 0 from rfl] using e
  have flip (p : Fin 4) :
      (SeriesGradient.total G (divide y (turnPoint V p))).re - (SeriesGradient.total G 0).re =
        F V - F 1 := by
    rw [x V (halfSpin p) _ ((app p).1.trans hv) (app p).2,empty,chartSum]
    ring
  simp only [flip,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul] at sum
  have y₀ : |F V - F 1| ≤ α^2*K*Forest.count M := by
    norm_num at sum
    linarith only [sum]
  refine (mul_le_mul_of_nonneg_left y₀ hb.le).trans_eq ?_
  unfold α
  rw [div_pow,div_pow,Real.sq_sqrt hb.le,div_pow]
  field_simp

#print axioms Represents.ball

end YMCS.Level.PureGuard
