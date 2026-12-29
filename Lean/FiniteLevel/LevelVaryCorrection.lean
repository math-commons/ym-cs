import LevelVaryBill
/-!
# A real subleading log on a single chart suffices for every frame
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

theorem History.admitted {k' : ℤ} {b' : ℝ}
    (f : History P a δ p w s r k' n M β C A G I b b') : Slice.Admitted I.a := by
  induction f with
  | bare => exact Slice.signed _ _
  | @step M β C A n G F I b d old B route E W core fiber fit guard pos ih =>
    exact W.closed ih pos.le

/-- The scalar includes all constants, without a bound on its volume dependence.
The spatial decay and angular radius for the remainder are free parameters. -/
def Correction (ht : 0 < t) (J ρ h β : ℝ) (k : ℕ) (I : Laws M) (F : Field M → ℝ) :=
  ∃ (H : Dens M) (c : ℝ), pays ht.le (J*k) H ∧
    ∀ u : Space M, ‖u‖ ≤ h →
      ‖I.a (lift u)‖ = exp (c + (chartSum ρ H u).re - β * normalizedAction β F (lift u))

def remainderAt (β : ℝ) (I : Laws M) (D : Field M → ℝ) (U : Field M) :=
  Real.log ‖I.a U‖ + β * D U

def RealChart (ht : 0 < t) (J ρ h β : ℝ) (k : ℕ) (I : Laws M) (D : Field M → ℝ) :=
  ∃ (H : Dens M) (c : ℝ), pays ht.le (J*k) H ∧
    ∀ (U : Field M) (g : Frames M) (u : Space M), ‖u‖ ≤ h → lift u = rotate g U →
      ‖I.a U‖ = exp (remainderAt β I D U - β * D U) ∧
      remainderAt β I D U = c + (chartSum ρ H u).re

theorem Correction.frames {ht : 0 < t}
    (f : Correction ht J ρ h β k I (candidate n P.t β A G))
    (old : P.Has n M β C A G) (inv : Slice.Admitted I.a) (room : Interior P a h) :
    RealChart ht J ρ h β k I (actionAt P n β A G) := by
  obtain ⟨H,c,p₀,b₀⟩ := f
  refine ⟨H,c,p₀,?_⟩
  intro U g u hu e
  have d : normalizedAction β (candidate n P.t β A G) (lift u) = actionAt P n β A G U := by
    rw [e,actionAt,read_orbit (g:=g) (fixed_pairs P.core old)
      (by rw [← e]; exact small_mono (room.core hu) (half_le_self P.core.pos.le))]
  have b₁ := b₀ u hu
  rw [d,e,inv.inv] at b₁
  unfold remainderAt
  rw [b₁,Real.log_exp,sub_add_cancel]
  exact ⟨rfl,rfl⟩

#print axioms History.admitted
#print axioms Correction.frames

end YMCS.Level.PureGuard
