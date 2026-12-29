import ChainSubst

/-!
# The joint rows read exactly the next stationary representative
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

variable {i₀ j₀ : Fin n} {T₅ : Field N → Field M} {m₀ d₀ : ℕ}

variable {V₆ : Set (View n N)} {C₆ : ℝ}

open YMCS.MeanSeries

variable {g₆ : Field M → ℂ} {x₆ : Site M} {x₇ : Site (Cells.fine l M)}

open YMCS.Ward
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {X₇ : AbsoluteComposition.Series (AngleSlot M)} {o₇ : ℂ}

open YMCS.Torus.Prediction
open YMCS.AnalyticHistory (tail axis color)
variable {Y₈ : Axis → Links (Cells.fine m M) (AbsoluteComposition.Series (AngleSlot M))}
    {T₈ : Field M → Field (Cells.fine m M)} {g₈ : Field (Cells.fine m M) → ℂ}
    {x₈ : Site (Cells.fine m M)} {X₈ : AbsoluteComposition.Series (AngleSlot (Cells.fine m M))}

variable {q₈ : ℕ}

variable {T₆ : Field N → Field (Cells.fine l M)}

variable {V₇ W₇ U₇ : Field M} {C₇ : Field N → Field M}
    {D₇ : AngleSlot M → AbsoluteComposition.Series (AngleSlot N)}
    {D₈ : AngleSlot (Cells.fine l M) → AbsoluteComposition.Series (AngleSlot M)}

variable {b₈ : Site N → Site M}


lemma ChainBound.read_zero (w : ChainBound p j b₈ D₇) (L : TwoFields.LiftRows l M (AngleSlot M))
    {u : AngleSlot N → ℝ} {v : AngleSlot M → ℝ}
    (hu : ∀ i, |u i| ≤ 1)
    (hv : ∀ i, |Sum.elim (0:Slice.Slot l M → ℝ) v i| ≤ 1)
    (eval : ∀ i, Evaluation.evaluate (unitPoint u hu) (D₇ i) = (v i:ℂ))
    (i : AngleSlot (Cells.fine l M)) :
    Evaluation.evaluate (unitPoint u hu) (composeZero L D₇ i) =
    Evaluation.evaluate (unitPoint _ hv) (L i) := by
  apply AbsoluteComposition.eval (chainPosition l (j+1) (Cells.start l ∘ b₈))
    p.s₂.disk.data.pos.le Set.univ
    (resize (unitScale l (j+1)) ∘ TwoFields.mark (TwoFields.corners l M))
    (L i) (withZero l D₇) (fun _ => Set.mem_univ _) w.zero_high
  intro k
  simp only [unitPoint,Occurrence.point]
  cases k with
  | inl k => simp [withZero]
  | inr k => exact eval k

lemma zero_stationary (v : ReadsLift p.s₂ E₁ p.t p.c ε p.ε L₅)
    (f : 0 < ε) (u : AngleSlot M → ℝ) (a : ‖u‖ ≤ p.c)
    (W : CoreForm E₁ p.t u) :
    ∃ y : AngleSlot (Cells.fine l M) → ℝ, ‖y‖ ≤ p.c ∧
      Equivalent (E₁.center (expPoint p.t u)) (expPoint p.t y) ∧
      ∀ h : ∀ i, |Sum.elim (0:Slice.Slot l M → ℝ) u i| ≤ 1,
        ∀ i, Evaluation.evaluate (unitPoint _ h) (L₅ i) = (y i:ℂ) := by
  have t : 0 ≤ p.ε/ε := div_nonneg p.room.scale.le f.le
  have q : (0:Modes l M) ∈ Gibbs.box (Free l M) (p.ε/ε) := by
    intro i
    simpa using t
  obtain ⟨_,y,b,k,r⟩ := v.motion u a W _ q
  rw [stationary (p:=p) W] at k
  have z : highArgument (scaleHigh p.s₂) ε (0 : Modes l M) = 0 := by
    funext i
    simp [highArgument]
  rw [z] at r
  exact ⟨y,b,k,r⟩

theorem ChainBound.join (w : ChainBound p j b₈ D₇) (s : RepresentsMap p T₅ D₇)
    (m : MapsChart p T₅) (e : ClassicalEdge p B₁ E₁ C₅) :
    ∃ D, ChainBound p (j+1) (Cells.start l ∘ b₈) D ∧ RepresentsMap p (C₅ ∘ T₅) D := by
  obtain ⟨ε,U,h,_,_,eq,t⟩ := e.move
  obtain ⟨L,v⟩ := t.coordinates h p.room.live eq
  refine ⟨_,w.prefix v.accepts,?_⟩
  intro u a
  obtain ⟨y,b,k,z⟩ := s u a
  obtain ⟨W⟩ := t.returns.forms y b
  obtain ⟨y',b',k',z'⟩ := zero_stationary v h y b W
  have g := e.respects (m _ ⟨u,a,rfl⟩) ⟨y,b,rfl⟩ k
  refine ⟨y',b',frame_join g (frame_join (frame_back (e.center y b)) k'),?_⟩
  intro hu i
  have hv : ∀ i, |Sum.elim (0:Slice.Slot l M → ℝ) y i| ≤ 1 := by
    rintro (i|i)
    · simp
    exact unit_box (b.trans v.room.le) _
  exact (w.read_zero L hu hv (z hu) i).trans (z' hv i)

#print axioms ChainBound.read_zero
#print axioms zero_stationary
#print axioms ChainBound.join

end YMCS.Marked.XJ.Match.Compatible
