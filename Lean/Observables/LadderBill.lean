import LadderRates

/-!
# Signed variation and rare events at an arbitrary prefix of the chosen history
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}



lemma original_beta (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T') :
    (z₀ 0).coupling = v.coupling * l.val^i := by
  induction plan with
  | start v _ e _ => simp [e]
  | @next _ _ β _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    change _ = β/l.val * _
    rw [pow_succ',← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact ih

def massPrice (p : Setup l τ k) (A C F : ℝ) (M : Shape) :=
  p.base+A*(Forest.count M/F^3)+C*(Forest.count M/F^3)*F

structure PrefixBill (l : ℕ+) (τ : ℝ) (k : ℤ) (p : Setup l τ k)
    (A C d : ℝ) (i : ℕ) (F : ℝ) {N M : Shape} (W : Laws N) (I J : Laws M) : Prop where
  mass : relativeMass l k M F i J.mass ≤ exp (massPrice p A C F M)
  error : relativeMass l k M F i (I.sub J).mass ≤ exp (-(d/8*F))
  events : ∀ f : Test M, f.rare W I (d*F) →
    relativeMass l k M F i (f.variation J) ≤ exp (-(d/8*F))

set_option maxHeartbeats 900000 in
theorem prefix_bill (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T')
    (prices : book.Balanced p.s₂ p.t p.L p.T n)
    (seq : ∀ j < n, RowStep l (z₀ j) (z₀ (j+1)))
    (sharp : Sharp l book p.C₂ p.C₃ n) (hi : i ≤ n)
    (small : Saving p D d (Forest.count v.grid/v.coupling^3) v.coupling A u)
    (price : Forest.Prices p.c₀ D)
    (w : Periods p.C₃ p.r p.t p.s₂.r (1/8) v.grid)
    (en : Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan)
    (ball : Schedule.every (BallTest p.C p.c₀ p.t₀) plan)
    (pos : Schedule.tails d p.t₀ (Forest.slope p.C 0 D) plan)
    (q : discrepancy (source l k v.grid v.coupling i) (book.offset i) ≤
      A*(Forest.count v.grid/v.coupling^3)+15*p.transport*(Forest.count v.grid/v.coupling^3)*v.coupling)
    (f : p.B ≤ v.coupling) :
    PrefixBill l τ k p A (p.rate D) d i v.coupling (original z₀ k) I J := by
  have L := le_refl v.coupling
  have vs : u.v = boxSize v := small.volume
  rw [← small.rate] at pos
  have ready := pay plan p.p₃ small.tests L vs w en pos
  have g := plan_grid plan prices seq sharp hi small ready
  have live : OnLedger v book k i I J := ⟨plan.run.forget.realized.1,
    read_loss prices hi p.room.live.le p.room.strict plan.run⟩
  have last := plan.last en
  have moments : 0 < i → Tilt (original z₀ k) J
      (momentPrice v.grid v.coupling (Forest.slope p.C 0 D))
      (energyWeight p.t₀ v.coupling) := by
    intro r
    exact ((plan.ball_pair ball r).moments price (p.large.trans f) live.1.run
      (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture
  have y := variation plan small.tests w L vs last moments
  have err := g.discrepancy
  rw [Laws.scale,live.2,plan.source_grid,original_beta plan] at y
  rw [original,Laws.scale,live.2,plan.source_grid,original_beta plan] at err
  refine ⟨small.original_mass small.room.1 q y,small.original_error small.room.1 q err,?_⟩
  intro r hr
  obtain ⟨s⟩ := positives plan small.tests w L (counts small.room.1 vs) last (f:=r)
    ⟨by rwa [small.rate],moments⟩
  have t := s.pay g.good g.positive live.1.run small.room.1
  change r.variation J ≤ _ at t
  rw [Laws.scale,live.2,plan.source_grid,original_beta plan] at t
  exact small.original_error small.room.1 q t

#print axioms original_beta
#print axioms prefix_bill

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
