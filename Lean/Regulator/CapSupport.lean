import AxialAbsolute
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

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}


lemma paired_domination {Y X : Laws M}
    (path : Run (Laws.start N β k) X Y) :
    ∀ V, Y.p V ≠ 0 → Y.e V ≠ 0 := by
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image
    (((determinant_continuous (N := N) k).norm.pow 2).continuousOn)
  have p : ∀ V, Y.p V ≤ K * Y.e V := by
    induction path with
    | start =>
      intro V
      change gauge β V * ‖determinant k V‖ ^ 2 ≤ K * gauge β V
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK (Set.mem_image_of_mem _ (Set.mem_univ _)))
        (gauge_pos _ _).le
    | @step l M s X Y _ c hs ih =>
      intro V
      simp only [Laws.out,Cut.applyK,← integral_const_mul]
      apply integral_mono (c.fiber hs Y.ip V) ((c.fiber hs Y.ie V).const_mul _)
      intro U
      simp only [smul_eq_mul]
      rw [mul_left_comm K]
      exact mul_le_mul_of_nonneg_left (ih U) (c.nn s U V)
  intro V h j
  apply h
  have g := (path.pairs (Laws.initial _ _ _)).1 V
  exact le_antisymm (by simpa only [j,mul_zero] using p V) g.right

lemma log_prices (M : Shape) (k : ℤ) (cap : Cap M k T₀ r t μ S₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ V : Field M, energy V ≤ S₀ →
      |Real.log ‖determinant k V‖| ≤ H := by
  let A := {V : Field M | energy V ≤ S₀}
  have h : IsCompact A := (isClosed_le energy_continuous continuous_const).isCompact
  have p : ContinuousOn (fun V => |Real.log ‖determinant k V‖|) A := by
    apply ContinuousOn.abs
    apply ContinuousOn.log (determinant_continuous k).norm.continuousOn
    intro V e
    apply norm_ne_zero_iff.mpr
    intro w
    have x := cap.det V e
    norm_num [w,ph] at x
  obtain ⟨H,hH⟩ := h.bddAbove_image p
  exact ⟨max H 0,le_max_right _ _,fun V f =>
    (hH (Set.mem_image_of_mem _ (show V ∈ A from f))).trans (le_max_left _ _)⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
