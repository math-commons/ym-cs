import RectRestore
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


set_option maxHeartbeats 650000 in
theorem restore_at
    (run₀ : Along p Q) (price : Forest.Prices p.c₀ D)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (f : p.B ≤ F)
    (t : Tall p.m M) (w : Periods p.C₃ p.r p.t p.s₂.r (1/8) M)
    (small : Saving p D (Forest.rejectionRate l ρ) (count M/F^3) F A u)
    (tall : Tall m.val M) (vol : count M/F^3 ≤ V)
    (range : ∀ B ≥ F, Forest.ReturnRange l τ p.r₀ p.r₀ k m.val V ρ B)
    (quote : ∀ {x}, Observed p Q M F n x →
      discrepancy (source l k M F n) x ≤ A*(count M/F^3) + 15*p.transport*(count M/F^3)*F) :
    Restored p Q M F n A (p.rate D) (Forest.rejectionRate l ρ) := by
  obtain ⟨z,W,m₁,e,b,run,zq,get⟩ := run₀ n M F f
  obtain ⟨v,_,bal,_,sharp,_,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,last,live,tr,ret⟩ := seen n le_rfl
  have i : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m₁]
  have j : (z 0).coupling = F*l.val^n := by simpa using b 0 (Nat.zero_le _)
  have ob : PathLog p Q M F n v.offset := ⟨z,v,I,J,T,m₁,e,rfl,zq,bal,⟨plan⟩⟩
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
  rw [← small.rate] at pos
  have ready := pay plan p.p₃ small.tests L vs (by rwa [m₁]) en pos
  have h := (ret u fit ready).1
  have err := h.discrepancy
  have save := h.saved
  have moments : 0 < n → Tilt (original z k) J
      (momentPrice (z n).grid (z n).coupling (Forest.slope p.C 0 D))
      (energyWeight p.t₀ (z n).coupling) := by
    intro r
    have u₁ := plan.ball_pair (ball _ le_rfl) r
    exact (u₁.moments price (by rw [e]; exact p.large.trans f) live.1.run
      (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture
  have y := variation plan small.tests (by rwa [m₁]) L vs last moments
  rw [Laws.scale,live.2,i,j,e] at y
  rw [original,Laws.scale,live.2,i,j,e] at err
  rw [original,i,j,e,small.rate] at save
  rw [i,j] at tr
  have a₁ := small.original_error small.room.1 q err
  have a₂ := small.original_mass small.room.1 q y
  refine ⟨z,v,I,J,T,plan,m₁,e,i,j,b,sharp,en,live,zq,bal,tr,
    a₁,a₂,save,small.probes (I := I) (J := J) tr a₁ a₂,a₂.trans (exp_le_exp.mpr small.normalized),h.live,ad,?_,?_⟩
  · rw [← e]
    apply schedule_pair p plan (ball _ le_rfl) (f.trans L)
    rw [m₁]
    exact fun i => p.wide.trans (t i)
  intro g hg
  obtain ⟨a⟩ := positives plan small.tests (by rwa [m₁]) L
    (counts (small.room.1.trans_le L) vs) last (f := g)
    ⟨by rwa [e,small.rate],moments⟩
  have j₁ := a.pay h.good h.positive live.1.run (small.room.1.trans_le L)
  change g.variation J ≤ _ at j₁
  rw [Laws.scale,live.2,i,j,e] at j₁
  exact small.original_error small.room.1 q j₁

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
