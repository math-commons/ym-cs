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


variable (a₀ : Double M N)
  {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  (baseReg : SmoothBranch E t c) (fullReg : SmoothBranch E' t c)
  (modes₀ : Free l N ≃ Free l M × Bool)
  (hp : ∀ i, (modes₀ i).1 = a₀.slot i)


include baseReg fullReg in
lemma centers_extend
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      E'.center (a₀.copy (expPoint t u)) = (a₀.finer l).copy (E.center (expPoint t u)))
    (b : ‖u‖ ≤ c) :
    E'.center (a₀.copy (expPoint t u)) = (a₀.finer l).copy (E.center (expPoint t u)) := by
  obtain ⟨s₀,ps,a,baseReg₀⟩ := baseReg
  obtain ⟨s',ps',a',baseReg'⟩ := fullReg
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  refine continue_real
    (u := fun w => (E'.center (a₀.copy (expPoint t w)) e).val i j)
    (v := fun w => ((a₀.finer l).copy (E.center (expPoint t w)) e).val i j)
    (lt_min ps ps') ?_ ?_ ?_ (b.trans_lt (lt_min a a'))
  · intro w hw
    exact (((baseReg' _ ((pull_norm a₀ w).trans_lt (lt_min_iff.mp hw).2)).1 e i j).comp w
      (pulled a₀).contDiff.contDiffAt)
  · intro w hw
    exact (baseReg₀ w (lt_min_iff.mp hw).1).1 ((a₀.finer l).project e.1,e.2) i j
  filter_upwards [h] with w h₁
  rw [h₁]

include baseReg fullReg in
theorem diagonal_extend
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ x,
      localOp E' t (pulled a₀ u) (a₀.diagonalMap l x) = a₀.diagonalMap l (localOp E t u x))
    (b : ‖u‖ ≤ c) (x) :
    localOp E' t (pulled a₀ u) (a₀.diagonalMap l x) = a₀.diagonalMap l (localOp E t u x) := by
  obtain ⟨s₀,ps,a,baseReg₀⟩ := baseReg
  obtain ⟨s',ps',a',baseReg'⟩ := fullReg
  ext i j
  refine continue_real
    (u := fun w => localOp E' t (pulled a₀ w) (a₀.diagonalMap l x) i j)
    (v := fun w => localOp E t w x (a₀.slot i) j)
    (lt_min ps ps') ?_ ?_ ?_ (b.trans_lt (lt_min a a'))
  · intro w hw
    exact (smooth_value (baseReg' _ ((pull_norm a₀ w).trans_lt (lt_min_iff.mp hw).2)).2.1
      _ i j).comp w (pulled a₀).contDiff.contDiffAt
  · exact fun w hw => smooth_value (baseReg₀ w (lt_min_iff.mp hw).1).2.1 _ _ _
  filter_upwards [h] with w h₁
  rw [h₁]
  rfl

include fullReg in
theorem perm_extend
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ x,
      localOp E' t (pulled a₀ u) (Forest.Repeated.exchange modes₀ x) = Forest.Repeated.exchange modes₀ (localOp E' t (pulled a₀ u) x))
    (b : ‖u‖ ≤ c) (x) :
    localOp E' t (pulled a₀ u) (Forest.Repeated.exchange modes₀ x) = Forest.Repeated.exchange modes₀ (localOp E' t (pulled a₀ u) x) := by
  obtain ⟨s',ps',a',baseReg'⟩ := fullReg
  ext i j
  have sm (x : Space2 l N) (i : Free l N) (w : AngleSlot M → ℝ) (hw : ‖w‖ < s') :
      ContDiffAt ℝ ω (fun v => localOp E' t (pulled a₀ v) x i j) w :=
    (smooth_value (baseReg' _ ((pull_norm a₀ w).trans_lt hw)).2.1 x i j).comp w
      (pulled a₀).contDiff.contDiffAt
  refine continue_real ps' (sm (Forest.Repeated.exchange modes₀ x) i) (sm x (Forest.Repeated.flip modes₀ i)) ?_ (b.trans_lt a')
  filter_upwards [h] with w h₁
  rw [h₁]
  rfl

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
