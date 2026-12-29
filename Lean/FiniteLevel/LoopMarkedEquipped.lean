import LoopMarkedFibers
/-!
# Uniform recorded histories with the marked choice of conversion data

Keep the extra witness from the retuned trial in the construction of RadiusDeck.setup_small.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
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


variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)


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


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

def WithFibers (x : Companion) (p : Setup l τ k) (γ D P : ℝ) (H₀ : ℕ) :=
  ∀ (n : ℕ) (M : Shape) (β : ℝ), p.B ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      x.atPrefix p.s₁ p.s₂ τ p.R p.K p.t n z ∧ (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      (∀ i ≤ n, Inputs.Stage l τ i (z i).grid (z i).coupling (z i).cov (z i).action ∧
        Describes p.t (z i).coupling (z i).action (z i).rows ∧ ∀ j, ‖tail (z i).rows j‖ ≤ P) ∧
      (∀ N, RootGauge.ClassicalCube l τ p.t P N) ∧
      TrialEnergyRun p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.r p.d τ p.L p.T p.C₂ p.C₃ k
        n H₀ z W (fun _ => p.ε) ∧
      PrefixBounds p.s₁ p.s₂ τ p.t p.b p.c p.R p.K p.ε γ D p.T k n z ∧
      HistoryTests p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.d p.ε τ p.L p.T k
        n z p.m p.r₀ p.C p.c₀ p.t₀

lemma WithFibers.plain {x : Companion} {p : Setup l τ k} {γ D P : ℝ} {H₀ : ℕ}
    (f : WithFibers x p γ D P H₀) : TrialEquipped p γ D P H₀ := by
  intro n M β h
  obtain ⟨z,W,_,q⟩ := f n M β h
  exact ⟨z,W,q⟩

theorem setup_fibers {P₀ : ℝ → ℝ → Prop} {a₀ y₀ v₀ : ℝ}
    (dsk : TestedFibers P₀ l τ k a₀ ξ y₀ v₀) :
    ∃ (u₁ : Companion) (p : Setup l τ k) (γ D cost μ P : ℝ) (H₀ : ℕ), Gate p.t ∧ P₀ p.s₂.r p.t ∧
      FoldBudget l k p.t p.c (rateOut p.s₂) γ D cost μ ∧ u₁.ready p.s₁ p.s₂ p.t a₀ ξ y₀ v₀ ∧
      WithFibers u₁ p γ D P H₀ := by
  obtain ⟨u₁,s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,γ,D',cost,μ,m,x,C,u,v,B,P,H₀,
    p₂,p₃,h,small₀,fit,ad,hd,w,i,e,p,j,u₀,g,res,budget,all⟩ := dsk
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
      obtain ⟨z,W,_,t₁,t₂,prices,_,_,run,_,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
      refine ⟨z,W,t₁,t₂,prices,run.forget,?_⟩
      intro tall book I J T plan pay loc
      obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
      exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩
  }
  refine ⟨u₁,p₀,γ,D',cost,μ,P,H₀,h,small₀,budget,fit,?_⟩
  intro n M β b₁
  obtain ⟨z,W,re,t₁,t₂,prices,st,cube,run,data,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
  refine ⟨z,W,re,t₁,t₂,prices,st,cube,run,data,?_⟩
  intro tall book I J T plan pay loc
  obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
  exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩

#print axioms WithFibers.plain
#print axioms setup_fibers
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
