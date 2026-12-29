import TripleLedger
import LossTerms
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}
variable {z₀ : ℕ → Level} {i : ℕ} {a : ℝ} {x₀ : Rows M} {book : Ledger z₀}

def Ledger.offset (u : Ledger z₀) (i : ℕ) := delta (u.collected i)

lemma Ledger.offset_eq (u : Ledger z₀) (i : ℕ) :
    u.offset i = ∑ j ∈ range i, delta (u.charge j) := by
  induction i with
  | zero => simp [Ledger.offset,delta,Ledger.collected]
  | succ i ih =>
    have e : u.collected (i+1) = u.collected i + u.charge i :=
      funext fun j => sum_range_succ _ _
    rw [sum_range_succ,← ih,Ledger.offset,e,delta_add]
    rfl

lemma Ledger.offset_next (u : Ledger z₀) (i : ℕ) :
    u.offset (i+1) - u.offset i = delta (u.charge i) := by
  rw [u.offset_eq,u.offset_eq,sum_range_succ,add_sub_cancel_left]

lemma common_log {f : ℝ} {A : ℝ} {d z x : ℂ}
    (hf : 0 < f) (h : (f:ℂ) * Complex.exp z * Complex.exp (-(A:ℂ)+x) * d ≠ 0) :
    Real.log ‖(f:ℂ) * Complex.exp z * Complex.exp (-(A:ℂ)+x) * d‖ =
      Real.log f + z.re - A + x.re + Real.log ‖d‖ := by
  have hd : d ≠ 0 := right_ne_zero_of_mul h
  simp only [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hf.le,
    Complex.add_re,Complex.neg_re,Complex.ofReal_re]
  rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hd),
    Real.log_mul (by positivity) (by positivity),Real.log_mul hf.ne' (by positivity),
    Real.log_exp,Real.log_exp]
  ring

lemma cancel_logs (U : Field M) (k : ℤ) {J : Laws M} (h : J.good)
    {f : ℝ} (hf : 0 < f) (A : ℝ) (z x : LawIndex → ℂ)
    (a : ∀ i, component J i U ≠ 0)
    (b : ∀ i, component J i U =
      (f:ℂ)*Complex.exp (z i) * Complex.exp (-(A:ℂ) + x i) *
        detPair (leftLevel k i) (rightLevel k i) U) :
    J.loss U = delta z + delta x := by
  have p (i) : Real.log ‖component J i U‖ =
      Real.log f + (z i).re - A + (x i).re +
        Real.log ‖detPair (leftLevel k i) (rightLevel k i) U‖ := by
    rw [b]
    exact common_log hf (by rw [← b]; exact a _)
  rw [← Laws.real_log_eq h]
  change gap (Real.log ‖component J .signed U‖) (Real.log ‖component J .empty U‖)
    (Real.log ‖component J .paired U‖) = _
  rw [p,p,p,← add_zero (delta z + delta x),← bare_delta k U]
  simp only [delta,logGap,gap,leftLevel,rightLevel]
  ring

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
