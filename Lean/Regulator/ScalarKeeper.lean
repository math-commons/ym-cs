import ScalarInterval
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

set_option maxHeartbeats 640000 in
lemma Restored.certificate {R : ℝ}
    (price : Forest.Prices p.c₀ D') (f : p.B ≤ F) (hi : 8 ≤ d*F)
    (s : p.response/(p.t₀*F^2) ≤ 1/2) (w : Periods p.C₃ p.r p.t p.s₂.r (1/8) M)
    (qt : ∀ {x}, Observed p (p.dataAt γ D) M F n x →
      discrepancy (source l k M F n) x ≤ A*(Forest.count M/F^3) + 15*p.transport*(Forest.count M/F^3)*F)
    (u : Restored p (p.dataAt γ D) M F n C R d) :
    ∃ J, ReadAt p γ D M F n J ∧ Band p D' A M F (log ‖removed l k F n J‖) := by
  obtain ⟨z,v,I,J,T,plan,m₁,e,i,j,_,_,en,live,zq,bal,tr,_,_,save,acc,_,at₀,_,ball,_⟩ := u
  subst M F
  have q := p.large.trans f
  have pos := zero_lt_one.trans_le q
  have read : ReadAt p γ D (z n).grid (z n).coupling n J :=
    ⟨(z n).action,path_of_prefix zq bal le_rfl plan⟩
  have obs : PathLog p (p.dataAt γ D) (z n).grid (z n).coupling n v.offset :=
    ⟨z,v,I,J,T,rfl,rfl,rfl,zq,bal,⟨plan⟩⟩
  have x := qt (x := v.offset n) ⟨_,obs.end_point,rfl⟩
  have r : Run (original z k) I J := live.1.run
  obtain ⟨B,a,vs,c,ap⟩ := available price q s
    (div_nonneg (Forest.count_pos (z n).grid).le (pow_nonneg pos.le 3))
  have g := variation plan a w le_rfl vs (plan.last en) (fun _ =>
    (ball.moments price q r (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture)
  rw [i,j,c,ap,vs] at g
  rw [original,i,j] at r
  refine ⟨J,read,range_at (source_pos l k _ pos n) (Laws.actual_positive ..) (Laws.initial _ _ _)
    ball price q r save hi at₀ tr acc g ?_⟩
  rwa [read_loss bal le_rfl p.room.live.le p.room.strict plan.run]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
