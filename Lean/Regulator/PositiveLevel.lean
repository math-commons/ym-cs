import PositiveOuter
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


open Forest (rowCost count LinkBall)
variable {η r₁ B C₄ c₀ t₀ s₀ : ℝ} {j₁ : Bool}
variable {F : Field M → ℝ} {P₁ A₁ : Field M → ℝ} {C₀ : Schur.Cov M}
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}

variable {σ₁ L₁ y₁ ρ₁ : ℝ} {hσ : 0 < σ₁}
variable (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

def LevelLower (t b z : ℝ) (i : ℕ) (v : Level) :=
  Lower v.grid t b z (normalizedAction v.coupling (action i t v))

include plan in
theorem Schedule.level_ball
    (price : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (loc : Localized t a b d k book i v J₁)
    (ha₁ : a ≤ 1) (ad : a < d) (res : Reserve t a b c r₁ s₂ ε)
    (inside : Inside t b η) (win : WilsonFree.Window ρ₁ B y₁ η)
    (prev : Level.reached l τ h ha D K R D₀ δ₀ J₀ ρ t i v)
    (disk : RouteDisk l τ h ha D K R D₀ δ₀ J₀ ρ t hσ.le L₁ y)
    (pos : 0 < y) (nn : 0 ≤ L₁) (width : Forest.Wide v.grid)
    (temp : InnerReady t b v.coupling y)
    (lower : 0 < i → LevelLower t b (t₀+2*c₀^2) i v) :
    BallTest (linkCost k ρ₁ B y₁ T₀ y L₁) c₀ t₀ i v J₁ := by
  intro ip
  have track := plan.run.forget.realized.1
  have reg := track.canonical.1
  have good := track.canonical.2.1
  have u := paired_domination track.run
  have core := disk prev
  have origin : action i t v 1 = 0 :=
    core.germ.eq_of_nhds.trans (tower_properties (data prev.ends.1).2.1).2.2.1
  obtain ⟨p,j,g,incl⟩ := temp
  have test (j₁ : Bool) :=
    (representation price hi ip loc ha₁ ad res good reg u origin p inside j₁).link
      (h := hσ) win p pos nn prev.ends.1 core j g incl (lower ip)
  exact ⟨width,test false,test true⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
