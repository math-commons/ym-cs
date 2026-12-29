import DeckLaw
import DeckOperators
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


def Turns (a : Double M N) (t c : ℝ) (J : Laws N) :=
  ∀ j : Bool, ∀ U, Reenters t c U → weightOf j J (a.roll U) = weightOf j J U

lemma turns_bare (a : Double M N) (k : ℤ) (β t c : ℝ) :
    Turns a t c (Laws.start N β k) := by
  intro j U _
  cases j
  · change gauge β _ = gauge β _
    rw [gauge,gauge,a.roll_energy]
  exact a.roll_paired β k U

lemma turns_extend (a : Double M N) {J : Laws N} (reg : J.Regular) (bc : c < b)
    (pc : 0 < c) (live : ∀ j, PatchLive (component J (lawOf j)) t b)
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ), ∀ j,
      weightOf j J (a.roll (expPoint t u)) = weightOf j J (expPoint t u)) :
    Turns a t c J := by
  rintro j U ⟨_,⟨u,z,rfl⟩,g,e⟩
  have hu : ‖u‖ ≤ c := by simpa using z
  let F := component J (lawOf j)
  have y := (live j).1
  have k : F (a.roll (expPoint t u)) = F (expPoint t u) := by
    refine continue_real (u := fun w => F (expPoint t (exchanged a w)))
      (v := fun w => F (expPoint t w)) (pc.trans bc) ?_ y ?_ (hu.trans_lt bc)
    · intro w hw
      exact (y _ ((exchange_norm a w).trans_lt hw)).comp w
        (exchanged a).contDiff.contDiffAt
    filter_upwards [h] with w hw
    simp only [F,exchange_exp,positive_component,hw]
  have w : a.roll (rotate g U) = rotate (g ∘ a.turn) (a.roll U) := by
    funext i
    simp only [Double.roll,rotate,a.roll_step,Function.comp_apply]
  unfold F at k
  have r := positive_regular reg j
  rw [e,w,r.inv,r.inv,positive_component] at k
  exact Complex.ofReal_injective k

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
