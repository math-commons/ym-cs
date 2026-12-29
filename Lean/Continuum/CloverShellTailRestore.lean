import CloverShellTailSlow
/-! Convert all simultaneous test charges into units of the original signed partition function. -/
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


open YMCS.Marked.Shell.MarkFlow (Proportional Guided proportional_of_cost)
variable {H₀ : ℕ} {P D₁ : ℝ}

open YMCS.Marked.Shell.MarkFlow (FundPath cover_signed slower slow_le smaller_event)

set_option maxHeartbeats 650000 in
theorem flexible_return (weak : 0 < ρ)
    (run₀ : TrialEquipped p γ D P H₀) (price : Forest.Prices p.c₀ D₁)
    (wide : 4 ≤ l.val) (hl : 2 ≤ l.val) (ht : 0 < τ) (f : p.B ≤ F)
    (t : Tall p.m M) (w : Periods p.C₃ p.r p.t p.s₂.r (1/8) M)
    (small : Saving p D₁ (Forest.rejectionRate l (slower l ρ)) (Forest.count M/F^3) F A u)
    (gap : u.η = u.d/4)
    (tall : Tall m.val M) (vol : Forest.count M/F^3 ≤ V)
    (range : ∀ B ≥ F, Forest.ReturnRange l τ p.r₀ p.r₀ k m.val V ρ B)
    (g : 5 ≤ Forest.rejectionRate l (slower l ρ)/32*F)
    (out : ∀ {N} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
      Run W I J → W.good → W.positive →
      (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l (slower l ρ)*F))
    (quote : ∀ {x}, Observed p (p.dataAt γ D) M F n x →
      discrepancy (source l k M F n) x ≤ A*(Forest.count M/F^3) + 15*p.transport*(Forest.count M/F^3)*F) :
    ∃ J X, Produced p γ D P H₀ n M F J X ∧
      Proportional p J (Z (inputGrid l n M) (F*l.val^n) k)
        (exp (Forest.rejectionRate l (slower l ρ)/16*F)) ∧
      FundPath p (slower l ρ) n F (source l k M F n) J := by
  obtain ⟨z,W,m₁,e,b,stage,_,run,zq,get⟩ := run₀ n M F f
  obtain ⟨v,_,bal,_,sharp,trial,seq,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,last,live,tr,ret⟩ := seen n le_rfl
  have i : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m₁]
  have j : (z 0).coupling = F*l.val^n := by simpa using b 0 (Nat.zero_le _)
  have ob : PathLog p (p.dataAt γ D) M F n v.offset := ⟨z,v,I,J,T,m₁,e,rfl,zq,bal,⟨plan⟩⟩
  have q := quote (x := v.offset n) ⟨_,ob.end_point,rfl⟩
  obtain ⟨ad,ball⟩ := get (by rwa [m₁]) v I J T plan bal loc
  have L : F ≤ (z n).coupling := e.ge
  have vs : u.v = boxSize (z n) := by
    change u.v = Forest.count (z n).grid / (z n).coupling^3
    rw [m₁,e,small.volume]
  have fit : Axial.Fits u l p.C₂ p.C₃ z n :=
    ⟨small.grow,small.charge,vs,by rw [e]; exact small.room⟩
  have pos := plan.evidence hl ht p.small.le price range L (by rwa [m₁])
    (by rw [← vs,small.volume]; exact vol) ad (ball _ le_rfl)
  have le : u.d ≤ Forest.rejectionRate l ρ := by rw [small.rate]; exact slow_le l weak
  have ready := pay_flex plan p.p₃ small.tests le L vs (by rwa [m₁]) en pos
  obtain ⟨h,A₀,route,bill⟩ := propagate_flexible (p₀:=p) seq sharp bal p.room.live
    p.room.strict plan fit le_rfl ready ad ht wide gap
  have xe : (original z k).scale J = exp (v.offset n) * (source l k M F n).reference := by
    rw [original,Laws.scale,live.2,i,j]
    rfl
  rw [xe,e,small.rate] at bill
  have err := h.discrepancy
  have moments : 0 < n → Tilt (original z k) J
      (momentPrice (z n).grid (z n).coupling (Forest.slope p.C 0 D₁))
      (energyWeight p.t₀ (z n).coupling) := by
    intro r
    have u₁ := plan.ball_pair (ball _ le_rfl) r
    exact (u₁.moments price (by rw [e]; exact p.large.trans f) live.1.run
      (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture
  have y := variation plan small.tests (by rwa [m₁]) L vs last moments
  rw [Laws.scale,live.2,i,j,e] at y
  rw [original,Laws.scale,live.2,i,j,e] at err
  rw [i,j] at tr
  have a₁ := small.original_error small.room.1 q err
  have a₂ := small.original_mass small.room.1 q y
  subst M
  have chain := plan.chain ht ad
  have chain₀ := chain
  rw [e] at chain₀
  have g₀ := out chain₀ live.1.run (Laws.initial _ _ _) (Laws.actual_positive ..)
  have rare (f : Comparison.Test (z n).grid)
      (hh : f.rare (original z k) I (Forest.rejectionRate l (slower l ρ)*F)) :
      relativeMass l k (z n).grid F n (f.variation J) ≤ exp (-(Forest.rejectionRate l (slower l ρ)/8*F)) := by
    obtain ⟨a⟩ := positives plan small.tests w L
      (counts (small.room.1.trans_le L) vs) last (f := f)
      ⟨by rw [e,small.rate]; exact hh,moments⟩
    have j₁ := a.pay h.good h.positive live.1.run (small.room.1.trans_le L)
    change f.variation J ≤ _ at j₁
    rw [Laws.scale,live.2,i,j,e] at j₁
    exact small.original_error small.room.1 q j₁
  have a₃ := rare _ g₀
  have a₄ := a₂.trans (exp_le_exp.mpr small.normalized)
  have ps := small.room.1
  subst F
  refine ⟨J,_,.last zq bal trial b stage plan.run.tested
    ⟨_,path_of_prefix zq bal le_rfl plan⟩,proportional_of_cost ps g tr a₁ a₄ a₃,?_⟩
  have two := cover_signed (ρ:=slower l ρ) ps a₃
  rw [source,← i,← j] at two ⊢
  refine ⟨I,A₀,route,?_,two⟩
  intro x hx
  have d₁ := small.original_error small.room.1 q (bill x hx)
  have one := cover_signed (ρ:=slower l ρ) ps d₁
  rw [source,← i,← j] at one
  exact one

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation


