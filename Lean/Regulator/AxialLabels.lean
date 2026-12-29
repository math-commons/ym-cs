import AxialEvaluation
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

open YMCS.RootCount YMCS.PhysicalRows
abbrev Array (l : ℕ+) (M : Shape) := RootIndex l M → HighSeries l M

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

def flag (a : Label l M) : Bool :=
  match a.val.1 with
  | .inl _ => false
  | .inr _ => decide (2 ≤ deg a.val.2)

lemma flagged (s : Scale l m H) (G : Array l M) :
    ∀ a, flag a = true →
      2 ≤ (vertices s G).d a ∧ (vertices s G).d a = (vertices s G).p a := by
  rintro ⟨⟨(i|j),n⟩,h⟩ <;> simp [flag,vertices,powerAt,surplus]

def mix (U₁ U₂ : Array l M) : Array l M :=
  Sum.elim (fun i => U₁ (.inl i)) (fun i => fromDegree 2 (U₂ (.inr i)))

lemma mix_bound (a : Anchored s D U₁) (b : Anchored s D U₂) :
    Anchored s D (mix U₁ U₂) := by
  constructor
  · rintro (i|i)
    · exact a.price _
    · exact (select_bound _ _ _).trans (b.price (.inr i))
  · rintro (i|i) n hn
    · exact a.starts _ _ hn
    · change entry n (fromDegree 2 (U₂ (.inr i))) = 0
      rw [fromDegree,select_entry,b.starts _ _ hn,ite_self]

lemma vacant (h : 0 ≤ D) : Anchored s D (0 : Array l M) :=
  ⟨fun _ => (zeroCost _).trans_le h,fun _ n _ => at_zero_entry n⟩

lemma strip (s : Scale l m H) (a : Label l M) :
    (if flag a = false then coefficient s (mix U₁ U₂) a else 0) =
      coefficient s (mix U₁ 0) a := by
  rcases a with ⟨⟨i,n⟩,h⟩
  rcases i with i | j
  · rfl
  · by_cases b : 2 ≤ deg n <;>
      simp [flag,coefficient,mix,fromDegree,select_entry,at_zero_entry,b]

theorem common_read (s : Scale l m H) (P : Parameters) (X : Modes l M) :
    SourceRows.part (vertices s (mix U₁ U₂)) P flag false X =
      ∑' a, (vertices s (mix U₁ 0)).term P X a := by
  refine tsum_congr fun a => ?_
  have k := strip (U₁ := U₁) (U₂ := U₂) s a
  by_cases u : flag a = false
  · rw [if_pos u] at k ⊢
    simp only [Input.term,vertices,k]
    rfl
  · rw [if_neg u] at k ⊢
    simp only [Input.term,vertices,← k,smul_zero]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
