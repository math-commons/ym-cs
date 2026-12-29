import ClassGauge

/-!
# Consecutive stationary maps with the actual classical actions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

open YMCS.Torus.Vacuum.Slice (Form Modes)
open YMCS.Torus.Vacuum.Slice.Continuation
open Forest.Repeated
variable {ε : ℝ} {Y₁ : Field (Cells.fine l M)} {D₃ : Field (Cells.fine l M) → ℝ}
    {T₃ : Form (Slice.bare l M τ D₃ Y₀ Y₁)} {U₁ : Comparison.Window l M}

variable {A₁ P₁ : Field (Cells.fine l M) → ℝ}
    {B₁ : Branch l M β τ A₁} {E₁ : Branch l M β τ P₁} {hε : 0 ≤ heat τ ε}
    {u₁ : Slice.AngleSlot M → ℝ}

variable {ι 𝒜 : Type} [Fintype ι] [LinearOrder ι] [Countable 𝒜]
    {V₀ : Vertices.Input ι 𝒜 Colour.Triple ℂ}
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin n)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin n → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin n} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin n → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin n → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

variable {q₅ : Fin n → Site M} {w₁ : Fin n → ℝ}
variable {L₅ : TwoFields.LiftRows l M (AngleSlot M)}

variable {z z₁ : Fin n → ℂ} {T₀ T₁ : ℝ} {ψ₁ : Fin n → Field M → ℂ}

variable {K : ℝ} {V₅ : Set (View n M)} {C₅ : Field M → Field (Cells.fine l M)}

variable {D₂ : Allowance S₀} {t₀ : ℝ} {h₀ : ℕ}


/-- The chart may be regauged at any step. The next action is fixed by
the minimizing branch of the preceding one. -/
structure ClassicalEdge (p : Setup l τ k) (B : Branch l M β τ A₁)
    (E : Branch l M β τ P₁) (C : Field M → Field (Cells.fine l M)) : Prop where
  origin : WilsonPast l τ β A₁
  solved : ∃ D, Solved τ (Cells.fine l M) β D A₁
  regular : SmoothBranch E p.t p.c
  move : ∃ ε : ℝ, ∃ U : Comparison.Window l M,
    0 < ε ∧ ε ≤ p.ε ∧ β*ε^2 = (l.val:ℝ) ∧ p.s₂.r = p.s₁.r ∧
    Slice.Continuation.Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E U
  center : SameCenter p E C
  small : MapsChart p C

lemma actual_edge (origin : WilsonPast l τ β A₁)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : RecordedSource p B₁ E₁ ε J₀ U₁)
    (e : 0 < ε) (a : ε ≤ p.ε) (s : β*ε^2 = (l.val:ℝ)) :
    ∃ C, ClassicalEdge p B₁ E₁ C := by
  obtain ⟨C,u,x⟩ := choose_small src.2.2
  exact ⟨C,origin,h.solved,h.localAt,⟨_,_,e,a,s,src.2⟩,u,x⟩

inductive Arc (p : Setup l τ k) :
    {M : Shape} → (Field M → ℝ) → ℝ → {N : Shape} → (Field N → Field M) → ℕ → Prop where
  | stop {M : Shape} (Y : Field M → ℝ) (β : ℝ) : Arc p Y β id 0
  | cons {M N : Shape} {β : ℝ} {A P : Field (Cells.fine l M) → ℝ}
      {B : Branch l M β τ A} {E : Branch l M β τ P}
      {C : Field M → Field (Cells.fine l M)} {T : Field N → Field M} {d : ℕ}
      (edge : ClassicalEdge p B E C) (tail : Arc p B.output (β/l.val) T d) :
      Arc p A β (C ∘ T) (d+1)

variable {T₅ : Field N → Field M}

lemma Arc.small (a : Arc p Y β T₅ j) : MapsChart p T₅ := by
  induction a with
  | stop => exact fun _ h => h
  | cons e _ ih => exact fun U h => e.small _ (ih U h)

structure IndexSet (p : Setup l τ k) (A : Locations n) (Y : Field M → ℝ)
    (β : ℝ) (h : ℕ) (V : Set (View n M)) : Prop where
  now : currentView (address M A) h ∈ V
  paths : ∀ v ∈ V, v.height ≤ h ∧ v.sites = address v.target A ∧
    Arc p Y β v.pull (h-v.height)

lemma first_index (p : Setup l τ k) (A : Locations n) (Y : Field M → ℝ) (β : ℝ) :
    IndexSet p A Y β 0 {currentView (address M A) 0} := by
  refine ⟨rfl,?_⟩
  rintro _ rfl
  exact ⟨le_rfl,rfl,.stop _ _⟩

lemma IndexSet.extend (a : IndexSet p A B₁.output (β/l.val) j V₅)
    (e : ClassicalEdge p B₁ E₁ C₅) :
    IndexSet p A A₁ β (j+1) (before V₅ C₅ (address (Cells.fine l M) A) j) := by
  refine ⟨Set.mem_insert _ _,?_⟩
  rintro v (rfl|⟨w,h,rfl⟩)
  · refine ⟨le_rfl,rfl,?_⟩
    simp only [currentView,Nat.sub_self]
    exact .stop _ _
  obtain ⟨z,y,x⟩ := a.paths w h
  refine ⟨z.trans (Nat.le_succ _),y,?_⟩
  simp only [View.pre,show j+1-w.height = j-w.height+1 by omega]
  exact .cons e x

#print axioms actual_edge
#print axioms Arc.small
#print axioms first_index
#print axioms IndexSet.extend

end YMCS.Marked.XJ.Match.Compatible
