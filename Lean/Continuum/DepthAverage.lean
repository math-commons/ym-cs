import DepthData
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

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
open YMCS.Vertices
open YMCS.MarkedIntegral (Bounded)
open TwoFields
variable {T : Parameters} {s : Scale l 1 1}
    {G G₁ G₂ : JointSource l M} {L₂ : JointLift l M}
    {I J₀ : Type}
open YMCS.Variation.Depth YMCS.PatchLaw
variable {α : ℝ} {U : AngleSlot M → ℝ} {X₀ : Slot l M → ℝ}
variable {z w : Sample p M p.T} {u v : ℕ → Sample p M p.T}
variable {r : ∀ i, Complete (u i)} {r' : ∀ i, Complete (v i)}

def Complete.exponent (a : Complete z) := sourceSeries a.G a.T.t
def Complete.det (a : Complete z) := trimRows (a.det₁+a.det₂)
def Complete.detSeries (a : Complete z) := ∑ j, a.det j

def sourcePrice (p : Setup l τ k) (M : Shape) (B : ℝ) :=
  (Fintype.card (RootIndex l M):ℝ) * (max 1 B * baseCharge p)

lemma Complete.price_P (a : Complete z) (b : z.F ≤ B) : ‖a.exponent‖ ≤ sourcePrice p M B := by
  rw [exponent,a.temp]
  exact source_bound a.priced z.pos b

lemma Complete.price_det (a : Complete z) : ‖a.detSeries‖ ≤ Forest.count M * p.L :=
  sum_paid _ (fun i => (boundNorm _ _).trans ((YMCS.AnalyticHistory.no_loss _ _).trans (a.detPrice i)))

lemma Complete.price_Y (a : Complete z) (u : AngleBox M p.c) :
    ‖capValue p a.Y u‖ ≤ Forest.count M * p.C₂ := by
  change ‖sumAt a.Y u.val‖ ≤ _
  rw [sum_value _ (unit_box (u.property.trans (smaller p).le))]
  exact (FixedSeries.bound p.room.live.le (smaller p).le (coord u.property) _).trans
    (sum_paid _ (fun i => (boundNorm _ _).trans ((a.high i).trans
      (div_le_self p.p₂ (p.large.trans z.above)))))

lemma Complete.combine (a : Complete z) (u : AngleBox M p.c) :
    sumAt (z.g z.x).rows u.val =
      sumAt a.det u.val + (capValue p a.Y u - capValue p a.Y (origin p M)) := by
  have hu := unit_box (u.property.trans (smaller p).le)
  have q := a.acc 0 (fun _ => by simp)
  have z₀ : sumAt (z.g z.x).rows 0 = 0 := by
    simp only [sumAt,(z.physical.correction z.pos z.fee).1.2.1,sum_const_zero]
  rw [z₀,add_zero] at q
  rw [det,read_trim _ hu]
  change _ = _ + (sumAt a.Y u.val - sumAt a.Y 0)
  linear_combination a.acc _ hu - q

set_option maxHeartbeats 500000 in
lemma Complete.compare (a : Complete z) (b : Complete w) (e : z.F = w.F)
    (u : AngleBox M p.c) (d : ∀ x : Slot l M → ℝ, ‖x‖ ≤ 1/2 →
      ‖Complex.exp (evaluateReal a.exponent (Sum.elim x u.val)) -
        Complex.exp (evaluateReal b.exponent (Sum.elim x u.val))‖ ≤ ε) :
    ‖Complex.exp (capValue p a.Y u) - Complex.exp (capValue p b.Y u)‖ ≤ ε := by
  have hu := unit_box (u.property.trans (smaller p).le)
  letI := cut_prob a.T l M
  have f := a.cut.trans b.cut.symm
  have g : a.T.t = b.T.t := by rw [a.temp,b.temp,e]
  have m : cutMeasure b.T l M = cutMeasure a.T l M := by rw [cutMeasure,cutMeasure,f,g]
  have ib := b.int _ hu
  rw [m] at ib
  change ‖Complex.exp (sumAt a.Y u.val) - Complex.exp (sumAt b.Y u.val)‖ ≤ ε
  rw [a.mix _ hu,b.mix _ hu,m,← integral_sub (a.int _ hu) ib]
  obtain ⟨_,t⟩ := a.tuning
  have k (x : Modes l M) : ‖cutExp p.s₂ a.T a.G u.val x - cutExp p.s₂ b.T b.G u.val x‖ ≤ ε := by
    rw [cutExp,cutExp,← clip_same p.s₂ f g]
    exact d _ (clip_bound t x)
  simpa using norm_integral_le_of_norm_le_const (μ := cutMeasure a.T l M) (ae_of_all _ k)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
