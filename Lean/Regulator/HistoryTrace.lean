import HistoryReturn
import CompactDepth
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

lemma Schedule.source_grid
    (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T') :
    N = inputGrid l i v.grid := by
  induction plan with
  | start _ a _ _ => exact a.symm
  | next _ _ _ _ _ _ _ ih => exact ih

/-- Uniform-in-depth terminal normalization against the original
complex integral. The mass is taken after the retained integrations. -/
theorem FixedMass.trace (pay : FixedMass S₀ M) :
    ∀ᶠ β : ℝ in atTop, ∀ n : ℕ,
      Torus.Z (inputGrid l n M) (β*l.val^n) k ≠ 0 ∧
      ∃ (v : Level) (I J : Laws v.grid) (T : Profile v.grid)
        (z : ℕ → Level) (u : Ledger z),
      v.grid = M ∧ v.coupling = β ∧
      Nonempty (Schedule (Recorded S₀.t S₀.c S₀.b k u) S₀.s₁ S₀.s₂ S₀.R S₀.K S₀.t S₀.c τ
        (fun _ => S₀.ε) (inputGrid l n M) (β*l.val^n) k n v I J T) ∧
      J.mass/4 ≤ ‖Torus.Z (inputGrid l n M) (β*l.val^n) k‖ ∧
      ‖Torus.Z (inputGrid l n M) (β*l.val^n) k‖ ≤ 2*J.mass := by
  obtain ⟨H,D,_,_,ready⟩ := pay
  filter_upwards [ready] with β g
  intro n
  obtain ⟨z,W,m,e,p,book,I,J,T,plan,_,_,_,_,_,_,_,ret,_⟩ := g.2 n
  have b : (z 0).coupling = β*l.val^n := by simpa using p 0 (Nat.zero_le _)
  have u : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m]
  have y : (original z k).trace = Torus.Z (inputGrid l n M) (β*l.val^n) k := by
    change Torus.Z (z 0).grid (z 0).coupling k = _
    rw [u,b]
  obtain ⟨p₀,j₁,j₂,_⟩ := ret.1
  rw [y] at p₀ j₁ j₂
  refine ⟨norm_pos_iff.mp p₀,z n,I,J,T,z,book,m,e,?_,j₁,j₂⟩
  rw [← b,← u]
  exact ⟨plan⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
