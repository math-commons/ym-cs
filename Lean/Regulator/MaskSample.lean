import MaskReturn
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

set_option maxHeartbeats 760000 in
theorem sample_at {c R : ℝ}
    (gate : Gate p.t) (ht : 0 < τ) (f : p.B ≤ F) (price : Forest.Prices p.c₀ D')
    (g : 5 ≤ d/32*F)
    (out : ∀ {N} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
      Run W I J → W.good → W.positive →
      (Forest.exterior M p.r₀).rare W I (d*F))
    (qt : ∀ {x}, Observed p (p.dataAt γ D) M F n x →
      discrepancy (source l k M F n) x ≤ A*(count M/F^3) + 15*p.transport*(count M/F^3)*F)
    (u : Restored p (p.dataAt γ D) M F n c R d) :
    ∃ J, DataAt p γ D D' A d M F n J := by
  obtain ⟨z,v,I,J,T,plan,m₁,e,i,j,_,_,_,live,zq,bal,tr,err,_,save,_,sm,at₀,ad,ball,rare⟩ := u
  subst M F
  have q := p.large.trans f
  have pos := zero_lt_one.trans_le q
  have read : ReadAt p γ D (z n).grid (z n).coupling n J :=
    ⟨(z n).action,path_of_prefix zq bal le_rfl plan⟩
  have obs : PathLog p (p.dataAt γ D) (z n).grid (z n).coupling n v.offset :=
    ⟨z,v,I,J,T,rfl,rfl,rfl,zq,bal,⟨plan⟩⟩
  have x := qt (x := v.offset n) ⟨_,obs.end_point,rfl⟩
  have r : Run (original z k) I J := live.1.run
  have o := rare _ (out (plan.chain ht ad) r (Laws.initial _ _ _) (Laws.actual_positive ..))
  rw [original,i,j] at r
  refine ⟨J,read,at₀,?_,gate,recorded_rows zq bal plan.run.tested gate,I,r,tr,accurate_on_flat pos g tr err sm o⟩
  exact center_upper (source_pos l k _ pos n) (Laws.actual_positive ..) (Laws.initial _ _ _)
    ball price q p.power.le r save (by
      rw [Real.exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num
      linarith only [add_one_le_exp (d*(z n).coupling),g])
    at₀ (read_loss bal le_rfl p.room.live.le p.room.strict plan.run) x

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
