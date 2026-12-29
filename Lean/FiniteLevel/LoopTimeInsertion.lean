import LoopTimeChronology
/-!
# Chronologically ordered correlation functions and cyclic generation by operators
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

variable [CompleteSpace E]

namespace Model
variable (A : Model S E)

def run : Sequence → E
  | [] => A.vacuum
  | (t,i)::v => A.flow.T t (A.M i (run v))

theorem ordered_action (v : Sequence) : A.run v = A.state (record v) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨t,i⟩ := p
    rw [run,ih,A.insert,A.shift,record]

lemma labels (i : ℕ) (w : History) :
    ⟪A.vacuum,A.M i (A.state w)⟫_ℂ = S ((0,i)::w.word) := by
  rw [vacuum,A.insert,A.basis.inner]
  rfl

theorem amplitude (v : Sequence) :
    ⟪A.vacuum,A.run v⟫_ℂ = S (record v).word := by
  rw [vacuum,A.ordered_action,A.basis.inner]
  rfl

theorem all_dates (w : Tape ℝ) :
    ∃ (t : ℝ) (v : Sequence), (record v).word.Perm (move t w) ∧
      S w = ⟪A.vacuum,A.run v⟫_ℂ := by
  obtain ⟨t,v,h⟩ := ordered w
  exact ⟨t,v,h,by rw [A.amplitude,A.law.perm h,A.law.stationary]⟩

theorem state_perm {x y : History} (h : x.word.Perm y.word) :
    A.state x = A.state y := by
  apply A.basis.ext
  intro z
  rw [A.basis.inner,A.basis.inner]
  exact A.law.perm ((h.map _).append_right _)

theorem cyclic : Dense (Submodule.span ℂ (Set.range A.run) : Set E) := by
  refine A.basis.total.mono (Submodule.span_mono ?_)
  rintro _ ⟨x,rfl⟩
  obtain ⟨v,h⟩ := chronology x
  exact ⟨v,(A.ordered_action v).trans (A.state_perm h)⟩

lemma two_point (i j : ℕ) (t : ℝ≥0) :
    ⟪A.M i A.vacuum,A.flow.T t (A.M j A.vacuum)⟫_ℂ = S [(0,i),(t,j)] := by
  rw [vacuum,A.insert,A.insert,A.shift,A.basis.inner]
  simp only [overlap,History.mark,put,empty,later,move,reverse,retime_cons,neg_zero,zero_add]
  rfl

lemma reflected_product (u v : Sequence) :
    ⟪A.run u,A.run v⟫_ℂ = S (reverse (record u).word ++ (record v).word) := by
  rw [A.ordered_action,A.ordered_action,A.basis.inner]
  rfl

end Model

theorem Grid.reconstruction {G : Grid ℕ} (d : G.Grows atTop) (l : ℕ) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox)
      (S : Data) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (A : Model S H),
      Converges G.beta l G.loops φ P ∧ (G.along φ).HasLimit atTop l S ∧
      ∀ (v : Sequence) (p : ℕ → ℝ → ℤ),
        (G.along φ).Tracks atTop p (record v).word →
        Tendsto ((G.along φ).sample l p (record v).word) atTop
          (𝓝 ⟪A.vacuum,A.run v⟫_ℂ) := by
  obtain ⟨φ,S,P,h,b⟩ := Grid.compact d l
  obtain ⟨H,g,k,u,⟨A⟩⟩ := b.euclidean.reconstruct
  exact ⟨φ,P,S,H,g,k,u,A,h,b,fun v _ e => by rw [A.amplitude]; exact b.sample e⟩

#print axioms Model.ordered_action
#print axioms Model.labels
#print axioms Model.amplitude
#print axioms Model.all_dates
#print axioms Model.state_perm
#print axioms Model.cyclic
#print axioms Model.two_point
#print axioms Model.reflected_product
#print axioms Grid.reconstruction

end YMCS.Torus.WilsonLoop.Time
