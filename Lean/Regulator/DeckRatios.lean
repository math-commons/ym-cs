import DeckAccuracy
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

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


variable {p₀ : Setup l τ k} {C₄ : ℝ}

lemma ratio_interval {x y r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a : |Real.log x - Real.log y/2| ≤ r) :
    Real.exp (-(2*r)) ≤ x^2/y ∧ x^2/y ≤ Real.exp (2*r) := by
  have b : Real.log (x^2/y) = 2*(Real.log x-Real.log y/2) := by
    rw [Real.log_div (by positivity) hy.ne',Real.log_pow,Nat.cast_ofNat]
    ring
  rw [← Real.le_log_iff_exp_le (by positivity),← Real.log_le_iff_le_exp (by positivity),b]
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2]

/-- The ratio here includes the accumulated vacuum scalars. Both
arguments are allowed independent changes of gauge. -/
theorem AngularAccuracy.ratio {s₁ s₂ : p₀.Sample m₀ n β}
    (e : AngularAccuracy p₀ C₄ μ m₀ n β s₁ s₂)
    (x : AngularPositive p₀ m₀ n β s₁) (y : AngularPositive p₀ m₀ n β s₂)
    (a : Double s₁.last s₂.last) (m : ℕ) (h : 4 ≤ m) (w : Tall m s₁.last)
    (j : Bool) (U : Field s₁.last) (V : Field s₂.last) (f : Angles a p₀.t p₀.c U V) :
    let r := 4*Forest.coverBill s₁.last C₄ μ m 4
    Real.exp (-r) ≤ weightOf j s₁.Y U ^ 2 / weightOf j s₂.Y V ∧
      weightOf j s₁.Y U ^ 2 / weightOf j s₂.Y V ≤ Real.exp r := by
  have b := e a m h w j U V f
  obtain ⟨u,g,i,small,rfl,rfl⟩ := f
  have pos := y j i (pulled a u) ((pull_norm a u).trans small)
  rw [pull_exp] at pos
  have z := ratio_interval (x j g u small) pos b
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at z
  exact z

def ExactBoxes (z : Boxes p₀ m' β n) (C μ : ℝ) :=
  AngularPositive p₀ m'.val n β z.half ∧ AngularPositive p₀ m'.val n β z.full ∧
    AngularAccuracy p₀ C μ m'.val n β z.half z.full ∧
    Centers z (4*Forest.coverBill (halved m') C μ m'.val 4)

theorem SimultaneousAt.boxes (q : SimultaneousAt p₀ C₄ μ) (gate : Gate p₀.t)
    (e : p₀.m ≤ m'.val) (h : 4 ≤ m'.val) :
    ∃ f : Family p₀ m', ∀ β (v : p₀.B ≤ β) n, ExactBoxes (f β v n) C₄ μ := by
  suffices all : ∀ β, p₀.B ≤ β → ∀ n, ∃ z : Boxes p₀ m' β n, ExactBoxes z C₄ μ from
    ⟨fun β x n => (all β x n).choose,fun β x n => (all β x n).choose_spec⟩
  intro β v n
  obtain ⟨f,first,both⟩ := q _ e β v n
  obtain ⟨x,y,u⟩ := first _ (tall_half m')
  obtain ⟨z,w,r⟩ := first _ (tall_double m')
  let pair : Boxes p₀ m' β n := ⟨_,_,z,x,y,w⟩
  have ac : AngularAccuracy p₀ C₄ μ m'.val n β pair.half pair.full :=
    both _ (tall_half m') _ (tall_double m')
  refine ⟨pair,u,r,ac,?_⟩
  have d := ac pair.double _ h pair.half.size
  have fin (j : Bool) :=
    (le_abs_self _).trans (d j _ _ (angles_center _ p₀.room.live.le gate))
  rw [← pair.slab]
  have a := fin false
  have b := fin true
  simp only [weightOf, Bool.false_eq_true, ↓reduceIte] at a b
  constructor <;> linarith

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
