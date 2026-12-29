import HistoryReference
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

def doubled (m : ℕ+) : Shape := fun _ => 2*m
def halved (m : ℕ+) : Shape := fun i => if i = 0 then m else 2*m

lemma tall_double (m : ℕ+) : Tall m.val (doubled m) := by
  intro i
  change m.val ≤ 2*m.val
  omega

lemma tall_half (m : ℕ+) : Tall m.val (halved m) := by
  intro i
  unfold halved
  split
  · exact le_rfl
  · exact tall_double m i

theorem ratio_double (m : ℕ+) : count (doubled m) = 2*count (halved m) := by
  have num (A : Shape) : Fintype.card (Site A) = ∏ i, (A i).val := by simp [Site]
  rw [Forest.count,Forest.count,num,num]
  simp [Axis,Fin.prod_univ_three,doubled,halved]
  ring

structure Boxes (p : Setup l τ k) (m : ℕ+) (β : ℝ) (n : ℕ) where
  full : p.Sample m.val n β
  half : p.Sample m.val n β
  cube : full.last = doubled m
  slab : half.last = halved m
  base : p.Record β m.val n half
  cover : p.Record β m.val n full

abbrev Family (p : Setup l τ k) (m : ℕ+) :=
  ∀ β : ℝ, p.B ≤ β → ∀ n : ℕ, Boxes p m β n

theorem Setup.boxes (p : Setup l τ k) (ht : 0 < τ) (m : ℕ+) (e : p.m ≤ m.val) :
    Nonempty (Family p m) := by
  have g (β : ℝ) (b : p.B ≤ β) (n : ℕ) : Nonempty (Boxes p m β n) := by
    obtain ⟨X,x,p₁⟩ := p.sample ht b n m.val e _ (tall_double m)
    obtain ⟨Y,y,p₂⟩ := p.sample ht b n m.val e _ (tall_half m)
    exact ⟨⟨X,Y,x,y,p₂,p₁⟩⟩
  exact ⟨fun β b n => Classical.choice (g β b n)⟩

lemma Boxes.ratio (x : Boxes S₀ m' β n) :
    count x.full.last = 2*count x.half.last := by
  rw [x.cube,x.slab,ratio_double]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
