import OrbitRows

/-!
# Read a stationary lift on the same real chart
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


def liftRows (Y : Axis → Links (Cells.fine m M) (AbsoluteComposition.Series (AngleSlot M))) :=
  atSlot AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color Y

def ReadsArc (p : Setup l τ k) (T : Field M → Field (Cells.fine m M))
    (Y : Axis → Links (Cells.fine m M) (AbsoluteComposition.Series (AngleSlot M))) :=
  ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c →
    ∃ v : AngleSlot (Cells.fine m M) → ℝ, ‖v‖ ≤ p.c ∧
      Equivalent (T (expPoint p.t u)) (expPoint p.t v) ∧
      ∀ hu : ∀ i, |u i| ≤ 1, ∀ i, Evaluation.evaluate (unitPoint u hu) (liftRows Y i) = (v i:ℂ)

set_option maxHeartbeats 1200000 in
lemma PotentialBound.evaluate (z : PotentialBound p m M C Y₈)
    (x : ReadsArc p T₈ Y₈) (a : MapsChart p T₈) (y : OnOrbits p g₈)
    (r : FieldSeries p.t p.c g₈ X₈) :
    FieldSeries p.t p.c (g₈ ∘ T₈) (AbsoluteComposition.subst X₈ (liftRows Y₈)) := by
  intro u b d
  obtain ⟨v,t,e,w⟩ := x u b
  have k := unit_box (t.trans (chart_small p).le)
  have orbit := y _ _ (a _ ⟨u,b,rfl⟩) ⟨v,t,rfl⟩ e
  rw [Function.comp_apply,← orbit,← r v t k]
  let q : AngleSlot (Cells.fine m M) → _ := fun i =>
    resize (Ward.Path.ratio m) (locate i.1.1)
  apply AbsoluteComposition.eval (markCorner m M) p.s₂.disk.data.pos.le Set.univ q
    X₈ (liftRows Y₈) (fun _ => Set.mem_univ _)
    (fun i => (z.angle i.2 i.1.1 i.1.2).trans (min_le_left _ _))
  intro i
  rw [w d,unitPoint,Occurrence.point]

theorem PotentialBound.fourth (z : PotentialBound p m M C Y₈) (c : 0 ≤ C)
    (h : Continuation.Gate p.t) (x : ReadsArc p T₈ Y₈) (a : MapsChart p T₈)
    (y : OnOrbits p g₈) (u : Rated p x₈ g₈ B) :
    Rated p (parent m M x₈) (g₈ ∘ T₈)
      (Ward.Path.charge p.s₂.r C * Ward.Path.ratio m ^ 4 * B) := by
  obtain ⟨w,X,r,f,i,e⟩ := u.centerSeries h y
  refine ⟨w,_,z.at_one c r i e,?_⟩
  have o : OnOrbits p (fun U => g₈ U - w) := by
    intro U V b d q
    simp only [y U V b d q]
  exact z.evaluate x a o f

#print axioms PotentialBound.evaluate
#print axioms PotentialBound.fourth

end YMCS.Marked.XJ.Match.Compatible
