import DeckSetup
import DepthDeck

/-! Strengthening of DeckSetup from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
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


open Smoothing.MatrixData

lemma TrialEnergyRun.forget {s₁ s₂ : Scale l 1 1} {n H₀ : ℕ}
    {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (w : TrialEnergyRun s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n H₀ z₀ W cuts) :
    EnergyRun s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W cuts := by
  obtain ⟨u,e,b,f,g,_,h⟩ := w
  exact ⟨u,e,b,f,g,h⟩

def TrialEquipped (p : Setup l τ k) (γ D P : ℝ) (H₀ : ℕ) :=
  ∀ (n : ℕ) (M : Shape) (β : ℝ), p.B ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      (∀ i ≤ n, Inputs.Stage l τ i (z i).grid (z i).coupling (z i).cov (z i).action ∧
        Describes p.t (z i).coupling (z i).action (z i).rows ∧ ∀ j, ‖tail (z i).rows j‖ ≤ P) ∧
      (∀ N, RootGauge.ClassicalCube l τ p.t P N) ∧
      TrialEnergyRun p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.r p.d τ p.L p.T p.C₂ p.C₃ k
        n H₀ z W (fun _ => p.ε) ∧
      PrefixBounds p.s₁ p.s₂ τ p.t p.b p.c p.R p.K p.ε γ D p.T k n z ∧
      HistoryTests p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.d p.ε τ p.L p.T k
        n z p.m p.r₀ p.C p.c₀ p.t₀

lemma trial_equips {P γ D : ℝ} {H₀ : ℕ}
    (ready : TrialEquipped S₀ γ D P H₀) : Equipped S₀ γ D := by
  intro n M β h
  obtain ⟨z,W,x,y,u,_,_,w,s,g⟩ := ready n M β h
  exact ⟨z,W,x,y,u,w.forget,s,g⟩

theorem setup_trial (dsk : TrialTestedCoupled l τ k) :
    ∃ (p : Setup l τ k) (γ D cost μ P : ℝ) (H₀ : ℕ), Gate p.t ∧
      FoldBudget l k p.t p.c (rateOut p.s₂) γ D cost μ ∧ TrialEquipped p γ D P H₀ := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,γ,D',cost,μ,m,x,C,u,v,B,P,H₀,
    p₂,p₃,h,ad,hd,w,i,e,p,j,u₀,g,res,budget,all⟩ := dsk
  obtain ⟨D,_,y⟩ := Forest.WilsonBall.initial_ball k
  obtain ⟨B₀,v₀⟩ := eventually_atTop.1 y
  let p₀ : Setup l τ k := {
    s₁ := s₁, s₂ := s₂, R := R, K := K, t := t, a := a, b := b, c := c, r := r, d := d
    ε := ε, L := L, T := T, C₂ := C₂, C₃ := C₃, m := m, r₀ := x, C := max C D
    c₀ := u, t₀ := v, B := max B B₀, p₂ := p₂, p₃ := p₃, pos := h.pos, ad := ad, hd := hd
    wide := w, small := i, cost := e.trans (le_max_left _ _), low := p, power := j
    large := g.trans (le_max_left _ _), room := res
    root := fun {_} hw {_} width =>
      v₀ _ ((le_max_right _ _).trans hw) width (le_max_right _ _) u₀
    run := by
      intro n M β b₁
      obtain ⟨z,W,t₁,t₂,prices,_,_,run,_,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
      refine ⟨z,W,t₁,t₂,prices,run.forget,?_⟩
      intro tall book I J T plan pay loc
      obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
      exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩
  }
  refine ⟨p₀,γ,D',cost,μ,P,H₀,h,budget,?_⟩
  intro n M β b₁
  obtain ⟨z,W,t₁,t₂,prices,st,cube,run,data,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
  refine ⟨z,W,t₁,t₂,prices,st,cube,run,data,?_⟩
  intro tall book I J T plan pay loc
  obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
  exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
