import QuotientOrder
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}


lemma order_grows (b : 0 < σ) (h : 0 < a) (V : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ M : Shape, Forest.count M ≤ V*F^3 →
      √F ≤ orderExponent σ (a*F) (9*Forest.count M+1) := by
  have e : 0 < σ*a/8 := by positivity
  have r := (polynomial e (9*V+1) 6).and (eventually_ge_atTop (1/(σ*a/8)))
  filter_upwards [Real.tendsto_sqrt_atTop.eventually r,eventually_ge_atTop 1]
    with F l u M q
  obtain ⟨m,v⟩ := l
  have f : 0 < F := zero_lt_one.trans_le u
  have t : (√F)^6 = F^3 := by rw [show (6:ℕ) = 2*3 by rfl,pow_mul,sq_sqrt f.le]
  rw [t] at m
  have j := one_le_pow₀ u (n := 3)
  have a₀ := Forest.count_pos M
  have c : 1 ≤ 9*Forest.count M+1 := by linarith
  have g := log_nonneg c
  have w : log (9*Forest.count M+1) ≤ σ*a/8 * √F := by
    rw [log_le_iff_le_exp (by linarith)]
    exact le_trans (by linarith only [q,j]) m
  rw [orderExponent,le_div_iff₀ (by positivity)]
  have k : 1 ≤ σ*a/8 * √F := by linarith only [(div_le_iff₀ e).mp v]
  calc
    _ ≤ √F * (4*(σ*a/8*√F + σ*a/8*√F)) :=
      mul_le_mul_of_nonneg_left (by linarith only [w,k]) (sqrt_nonneg _)
    _ = σ*(a*F) := by
      rw [show √F * (4*(σ*a/8*√F+σ*a/8*√F)) = σ*a*(√F)^2 by ring,
        sq_sqrt f.le,mul_assoc]

theorem LocalBound.total (h : LocalBound s X Y (p.c/6) (charged p σ T))
    (q : QuantumRow p F J i X) (w : QuantumRow p F J' i Y) (b : 0 ≤ σ*T) :
    YMCS.PeriodicCoefficient.total (p.c/6) (defectTerms s X Y) ≤
      totalPrice p σ T (9*Forest.count M+1) :=
  (h.mass q w _).trans (combine_orders (by linarith [Forest.count_pos M]) b)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
