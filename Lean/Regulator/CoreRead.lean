import CoreRows
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

theorem recorded_rows {z : ℕ → Level} {v : Ledger z} {J : Laws (z n).grid}
    (zq : p.dataAt γ D n z) (bal : v.Balanced p.s₂ p.t p.L p.T n)
    (run : Recorded p.t p.c p.b k v n (z n) J)
    (gate : Gate p.t) (g : 0 < n) :
    ∃ X, DescribesAt p D (z n).coupling J X := by
  obtain ⟨y,e,u⟩ := run
  have eq : y = v.rows n := eq_of_heq (Sigma.mk.inj e).2
  subst y
  have s := zq.classicalCost n le_rfl g
  have f := (bal.1 n le_rfl .signed).1.1
  obtain ⟨_,h,t⟩ := u .signed
  refine ⟨⟨∑ i, (z n).rows i,∑ i, v.rows n .signed i⟩,
    sum_paid _ s,sum_paid _ (fun i => (boundNorm _ _).trans (f i)),_,h,?_⟩
  intro w b
  have l : ‖w‖ ≤ 1 := b.trans
    ((p.room.strict.le.trans p.room.stays).trans (p.ad.trans p.hd).le)
  have l₁ := gate.inside l
  have m := t w b
  simp only [Forest.component,leftLevel,rightLevel,detPair,det_zero,mul_one,
    candidate,if_neg g.ne',actionAt,← gate.reads (unit_box l),inverse_coords,
    divide_field p.pos,sum_total _ (unit_box (l₁.trans l)),sum_value _ (unit_box l)] at m
  rw [← gate.reads (unit_box l)]
  exact m

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
