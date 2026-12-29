import ViewTag

/-!
# Reserving all subsequent scalar subtractions at once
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

variable {H₅ : ℝ} {f₅ : Fin n → Field (Cells.fine l M) → ℂ}

def scaleCap (K : ℝ) (l : ℕ+) (w : Fin n → ℝ) (j : ℕ) (i : Fin n) :=
  3 * entrySize K l w j i

def AllowedShift (K : ℝ) (l : ℕ+) (w : Fin n → ℝ) (j : ℕ) (z : Fin n → ℂ) :=
  ∀ i, ‖z i‖ ≤ 5 * entrySize K l w j i

structure InBudget (p : Setup l τ k) (K : ℝ) (w : Fin n → ℝ) (j : ℕ)
    (V : Set (View n M)) (ψ : Fin n → Field M → ℂ) : Prop where
  incoming : Incoming ψ (scaleCap K l w j)
  analytic : Budgeted p (growth l) w V ψ (roomAt K j)

lemma InBudget.shifted_ok (h : InBudget p K w j V₅ ψ) (s : AllowedShift K l w j z)
    (a : 0 < K) (y : ∀ i, 0 < w i) :
    Incoming (shifted ψ z) (fullSize K l w j) := by
  refine h.incoming.shiftBy (fun i => ?_)
  rw [full_eq]
  unfold scaleCap
  have m := base_pos a y l j i
  linarith only [m,s i,mul_le_mul_of_nonneg_right (multiplier n) m.le]

lemma InBudget.price (h : InBudget p K w j V₅ ψ) (v : currentView q₅ j ∈ V₅)
    (a : 0 < K) (y : ∀ i, 0 < w i) :
    ChartFields p q₅ ψ (fullSize K l w j) :=
  h.analytic.chart v (full_pos a y l j) (normalization a y l j)

lemma ChartFields.translate (h : ChartFields p q₅ ψ w) (z : Fin n → ℂ) :
    ChartFields p q₅ (shifted ψ z) w := by
  obtain ⟨F,u,x,g⟩ := h
  refine ⟨F,u-z,x,fun i v b t => ?_⟩
  rw [g i v b t]
  simp only [shifted,Pi.sub_apply]
  ring

lemma scalar_total (e : 2 ≤ l.val)
    (a : 0 < K) (y : ∀ i, 0 < w i)
    (h : ∀ i, ‖z i‖ ≤ 3*entrySize K l w (j+1) i + 2*entrySize K l w j i)
    (b : AllowedShift K l w j z₁) :
    AllowedShift K l w (j+1) (z+z₁) := by
  intro i
  rw [Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  linarith only [h i,b i,grow_step e a y j i,(base_pos a y l j i).le]

#print axioms InBudget.shifted_ok
#print axioms InBudget.price
#print axioms ChartFields.translate
#print axioms scalar_total

end YMCS.Marked.XJ.Match.Compatible
