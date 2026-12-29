import QuotientLine
import QuotientWindow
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

def capPrice (p : Setup l τ k) := 8*(|p.T|+1)

lemma cap_large (p : Setup l τ k) : 8 ≤ capPrice p ∧ 8*p.T ≤ capPrice p := by
  unfold capPrice
  constructor <;> linarith [le_abs_self p.T,abs_nonneg p.T]

theorem AllComponents.complex (h : AllComponents p γ D σ T₀)
    (l₀ : T₀ ≤ T) (b : 0 ≤ σ*T) (r : F ≤ exp (σ*T/2)) (g : SideFloor 1 T M)
    (s : Rect M N) (x : ReadAt p γ D M F n J) (y : ReadAt p γ D N F n J')
    (q : QuantumRow p F J i X) (w : QuantumRow p F J' i Y)
    (z : AngleSlot M → ℂ) (v : ‖z‖ ≤ p.c/6) :
    ‖analyticDifference s X Y z‖ ≤ capPrice p * exp (-(σ*T/2)) := by
  obtain ⟨a,c⟩ := cap_large p
  have u : 0 < capPrice p := lt_of_lt_of_le (by norm_num) a
  let A := log (capPrice p)
  have d : exp A = capPrice p := exp_log u
  have j := at_I (split_diff v s X Y) (show A-σ*T ≤ A from sub_le_self _ b)
    (fun t e => by
      obtain ⟨o,f⟩ := split_real v t e
      rw [f,difference_on_real,sub_eq_add_neg A,exp_add,d]
      exact (h.real l₀ r g s x y q w o).trans
        (mul_le_mul_of_nonneg_right a (exp_pos _).le))
    (fun _ e => by rw [d]; exact (split_bounded q w v s e).trans c)
  rwa [split_at_I,show (A-σ*T+A)/2 = A + -(σ*T/2) by ring,exp_add,d] at j

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
