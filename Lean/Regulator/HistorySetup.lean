import BareBall
import ForwardIteration
import UncutInputs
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

open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

/-- Data fixed before the shape and the depth. The same restricted
windows serve in the two positive comparisons and in the mass test. -/
structure Setup (l : ℕ+) (τ : ℝ) (k : ℤ) where
  s₁ : Scale l 1 1
  s₂ : Scale l 1 1
  R : ℝ
  K : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  d : ℝ
  ε : ℝ
  L : ℝ
  T : ℝ
  C₂ : ℝ
  C₃ : ℝ
  m : ℕ
  r₀ : ℝ
  C : ℝ
  c₀ : ℝ
  t₀ : ℝ
  B : ℝ
  p₂ : 0 ≤ C₂
  p₃ : 0 ≤ C₃
  pos : 0 < t
  ad : a < d
  hd : d < 1
  wide : 2 ≤ m
  small : 0 < r₀
  cost : 0 ≤ C
  low : 0 < c₀
  power : 0 < t₀
  large : 1 ≤ B
  room : Reserve t a b c r s₂ ε
  root : ∀ {β : ℝ}, B ≤ β → ∀ {M : Shape}, Forest.Wide M →
    Forest.BallPair (Laws.start M β k) β C c₀ t₀
  run : ∀ (n : ℕ) (M : Shape) (β : ℝ), B ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      EnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W (fun _ => ε) ∧
      HistoryTests s₁ s₂ R K t a b c d ε τ L T k n z m r₀ C c₀ t₀

theorem make_setup (dsk : TestedIteration l τ k) : Nonempty (Setup l τ k) := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,m,x,C,u,v,B,
    p₂,p₃,h,ad,hd,w,i,e,p,j,u₀,g,res,all⟩ := dsk
  obtain ⟨D,_,y⟩ := Forest.WilsonBall.initial_ball k
  obtain ⟨B₀,v₀⟩ := eventually_atTop.1 y
  refine ⟨⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,m,x,max C D,u,v,max B B₀,
    p₂,p₃,h,ad,hd,w,i,e.trans (le_max_left _ _),p,j,g.trans (le_max_left _ _),res,?_,?_⟩⟩
  · intro β₀ y M width
    exact v₀ _ ((le_max_right _ _).trans y) width (le_max_right _ _) u₀
  intro n M β b₁
  obtain ⟨z,W,t₁,t₂,prices,run,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
  refine ⟨z,W,t₁,t₂,prices,run,?_⟩
  intro tall book I J T plan pay loc
  obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
  exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
