import AxialEnergyIteration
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

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

/-- One check on the coarsest box propagates back to all earlier boxes. -/
def Periods (C₃ r t μ H₀ : ℝ) (M : Shape) :=
  ∃ R, roomier M R ∧ 3 ≤ μ * R ∧ Forest.Fold.surcharge C₃ r (t/2) μ M R ≤ H₀

lemma scale_exp (l : ℕ+) {x : ℝ} (h : 3 ≤ x) :
    (l.val:ℝ)^3 * Real.exp (-(l.val*x)) ≤ Real.exp (-x) := by
  have u : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.property
  have e : (l.val:ℝ) ≤ Real.exp (l.val-1) := by
    simpa using Real.add_one_le_exp ((l.val:ℝ)-1)
  have d := pow_le_pow_left₀ (by positivity) e 3
  refine (mul_le_mul_of_nonneg_right d (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h)]

lemma Periods.finer (a : Periods C₃ r t μ H₀ M) (p : 0 ≤ C₃) (l : ℕ+) :
    Periods C₃ r t μ H₀ (fine l M) := by
  obtain ⟨R,u,v,h⟩ := a
  have g := Forest.Fold.amp_nn p r (t/2)
  have y : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.property
  refine ⟨l.val * R,?_,?_,le_trans ?_ h⟩
  · intro i
    have j := Nat.mul_le_mul_left l.val (u i)
    change 4*(l.val*R)+2 ≤ l.val*(M i).val
    rw [Nat.mul_add,Nat.mul_left_comm l.val 4] at j
    have s : 1 ≤ l.val := l.property
    omega
  · push_cast
    linarith only [v,mul_nonneg (sub_nonneg.mpr y) (show 0 ≤ μ*R by linarith)]
  rw [Forest.Fold.surcharge,Forest.Fold.surcharge,Forest.count,Forest.count,site_count,
    Forest.Fold.weights,Forest.Fold.weights]
  push_cast
  rw [show μ*(l.val*R) = l.val*(μ*R) by ring]
  have q := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scale_exp l v) g) (sq_nonneg r))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Site M)))
  linarith only [q]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
