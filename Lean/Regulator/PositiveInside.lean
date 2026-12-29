import PositiveInner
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


variable {A₁ P₁ F : Field M → ℝ} {C₀ : Schur.Cov M}
  {η s₀ r₁ B y₁ C₁ d₁ : ℝ} {j₁ : Bool}

open Forest (rowCost count)

def linkCost (k : ℤ) (r K ρ C y L : ℝ) := rowCost k r K ρ C + (4/y)^2*L

lemma Representation.inner
    (w : Representation F j₁ k t b β η C₁ (normalizedAction β P₁))
    (d : WilsonFree.Window r₁ B ρ η)
    (p : 0 < β)
    (pos : 0 < y) (old : Solved τ M β C₀ A₁) (pr : Proxy h.le K y β A₁ P₁)
    (j : β⁻¹ ≤ 1/2) (k₀ : 4/Real.sqrt β ≤ y)
    (inside : ∀ V : Field M, (∀ e, defect (V e) ≤ β⁻¹) →
      V ∈ patch M t b ∧ lift (Vacuum.coord V) = V)
    (U : Field M) (u : ∀ e, defect (U e) ≤ β⁻¹) :
    F 1 * Real.exp (-(linkCost k r₁ B ρ C₁ y K * count M)) ≤ F U := by
  obtain ⟨s,e⟩ := inside U u
  have z := proxy_inner old pr p j pos k₀ u e
  obtain ⟨x,t₁,f⟩ := (w.small U s).expansion d
  rw [t₁,normalizedAction,mul_div_cancel₀ _ p.ne']
  apply mul_le_mul_of_nonneg_left _ w.pos.le
  rw [Real.exp_le_exp,linkCost]
  linarith only [(abs_le.mp z).2,(abs_le.mp f).1]

lemma inner_domain (p : 0 < t) (hb : 0 < b) (py : 0 < y) :
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ β⁻¹ ≤ 1/2 ∧ 4/Real.sqrt β ≤ y ∧
      ∀ {M : Shape} (V : Field M), (∀ e, defect (V e) ≤ β⁻¹) →
      V ∈ patch M t b ∧ lift (Vacuum.coord V) = V := by
  obtain ⟨q,pq,e⟩ := inscribe p hb
  obtain ⟨s,ps,v⟩ := from_link py
  filter_upwards [inner_scales _ _ (lt_min pq ps) py] with β g
  obtain ⟨h,j,y₀,z⟩ := g
  refine ⟨h,j,z,fun {M} V u => ?_⟩
  have a := is_small h y₀ u
  obtain ⟨x,y,f⟩ := e (small_mono a (min_le_left _ _))
  exact ⟨⟨x,by simpa using y,f.symm⟩,(v (small_mono a (min_le_right _ _))).2.1⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
