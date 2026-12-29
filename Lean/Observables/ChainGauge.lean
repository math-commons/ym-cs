import OrbitTests

/-!
# Representatives may be chosen independently at each intermediate chart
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


lemma frame_back (e : Equivalent U₇ V₇) : Equivalent V₇ U₇ := by
  obtain ⟨g,rfl⟩ := e
  refine ⟨g⁻¹,?_⟩
  funext i
  simp only [Torus.rotate,Pi.inv_apply,inv_inv]
  group

lemma frame_join (e : Equivalent U₇ V₇) (d : Equivalent V₇ W₇) : Equivalent U₇ W₇ := by
  obtain ⟨g,rfl⟩ := e
  obtain ⟨h,rfl⟩ := d
  refine ⟨h*g,?_⟩
  funext i
  simp only [Torus.rotate,Pi.mul_apply,mul_inv_rev]
  group

lemma frame_self (U : Field M) : Equivalent U U := by
  refine ⟨1,?_⟩
  funext i
  simp [Torus.rotate]

lemma ClassicalEdge.respects (e : ClassicalEdge p B₁ E₁ C₅)
    (u : InPatch p U₇) (v : InPatch p V₇) (g : Equivalent U₇ V₇) :
    Equivalent (C₅ U₇) (C₅ V₇) := by
  obtain ⟨_,_,_,_,_,_,m⟩ := e.move
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_,cover,margin,_⟩ := m.data
  obtain ⟨y,a,rfl⟩ := u
  obtain ⟨z,b,rfl⟩ := v
  refine frame_join (frame_back (e.center y a)) (frame_join ?_ (e.center z b))
  obtain ⟨f,r⟩ := g
  have h := cover.2.2 (b.trans_lt margin)
  rw [r] at h ⊢
  exact ⟨_,core.kinetic.matched.1 _ f (cover.2.2 (a.trans_lt margin)) h⟩

def RepresentsMap (p : Setup l τ k) (T : Field N → Field M)
    (D : AngleSlot M → AbsoluteComposition.Series (AngleSlot N)) :=
  ∀ u : AngleSlot N → ℝ, ‖u‖ ≤ p.c →
    ∃ v : AngleSlot M → ℝ, ‖v‖ ≤ p.c ∧
      Equivalent (T (expPoint p.t u)) (expPoint p.t v) ∧
      ∀ hu : ∀ i, |u i| ≤ 1, ∀ i, Evaluation.evaluate (unitPoint u hu) (D i) = (v i:ℂ)

def identityRows (M : Shape) (i : AngleSlot M) := MeanSeries.letter i 1

lemma identity_map (p : Setup l τ k) (M : Shape) : RepresentsMap p id (identityRows M) := by
  intro u h
  exact ⟨u,h,frame_self _,fun e i => by rw [identityRows,letter_eval,mul_one]⟩

#print axioms frame_back
#print axioms frame_join
#print axioms frame_self
#print axioms ClassicalEdge.respects
#print axioms identity_map

end YMCS.Marked.XJ.Match.Compatible
