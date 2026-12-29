import DeckIteration
import HistoryIteration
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


lemma branch_same (s : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (B₁ B₂ : Branch l M β τ A) : B₁.center =ᶠ[𝓝 1] B₂.center := by
  filter_upwards [minimum B₁ s ht tendsto_id (Slice.center_tends B₂),
    minimum B₂ s ht tendsto_id (Slice.center_tends B₁),center_tree B₁,center_tree B₂]
    with V h k a b
  exact (k a).2 (h b).1

lemma rebranch (s : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (B₁ B₂ : Branch l M β τ A) (spec : Spectral B₁ t μ Λ ν θ hr Z) :
    Spectral B₂ t μ Λ ν θ hr Z := by
  obtain ⟨V,f,g,y⟩ := spec.root
  refine ⟨spec.upper,spec.series,⟨V,f,g,?_⟩,spec.log,spec.det⟩
  have k := (lifting.comp (small_field (M := M) t)).eventually (branch_same s ht B₂ B₁)
  filter_upwards [k,y] with u h e hu
  have d : leftAction B₂ (atField t u) = leftAction B₁ (atField t u) := by
    unfold leftAction
    rw [Function.comp_apply] at h
    rw [h]
  have trans {f g : Space2 l M → ℝ} (w : f = g)
      (c : ∃ W : Form g, Controls μ Λ W ∧
        YMCS.Jacobian.read (unitPoint u hu) Z = mat W.op ∧
        YMCS.Jacobian.read (unitPoint u hu) V = mat (YMCS.HighForm.root W.symm)) :
      ∃ W : Form f, Controls μ Λ W ∧ YMCS.Jacobian.read (unitPoint u hu) Z = mat W.op ∧
        YMCS.Jacobian.read (unitPoint u hu) V = mat (YMCS.HighForm.root W.symm) :=
    w.symm ▸ c
  exact trans d (e hu)

lemma spectral_signs (spec : Spectral B t μ Λ ν θ hr Z) (pos : 0 < ν)
    (i : Free l M) : 0 < Λ ∧ 0 ≤ θ := by
  have k := spec.series 1 (i,0)
  simp only [pow_one] at k
  have q : 0 ≤ θ := nonneg_of_mul_nonneg_right
    ((sum_nonneg (fun _ _ => SpatialCost.nonneg _ _)).trans k) pos
  obtain ⟨_,_,_,y⟩ := spec.root
  obtain ⟨F,h,_⟩ := y.self_of_nhds (unit_box (by simp))
  have z : pulse i 0 ≠ 0 := by
    intro e
    have j : pulse i 0 i 0 = 1 := by simp [pulse,unitAxis]
    rw [e] at j
    exact zero_ne_one j
  exact ⟨pos_of_mul_pos_left ((F.positive _ z).trans_le (h _).2) (sq_nonneg _),q⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
