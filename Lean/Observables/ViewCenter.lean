import ViewDefect

/-!
# Choosing a common recentering at each step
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


def CenteredOn (p : Setup l τ k) (ψ : Fin n → Field M → ℂ) (z : Fin n → ℂ) (w : Fin n → ℝ) :=
  ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ∀ i, ‖ψ i (expPoint p.t u) - z i‖ ≤ w i

def AtHeight (K : ℝ) (l : ℕ+) (j : ℕ) (w : Fin n → ℝ) (z : Fin n → ℂ) :=
  ∀ i, ‖z i‖ ≤ 3 * entrySize K l w (j+1) i + 2 * entrySize K l w j i

theorem choose_center (a : 0 < K) (y : ∀ i, 0 < w i) (b : 1 ≤ B)
    (now : currentView (parent l M ∘ q₄) j ∈ V₅)
    (r : InBudget p K w (j+1) (before V₅ C₅ q₄ j) φ)
    (m : FullCost p (parent l M ∘ q₄) (diffLift ψ φ C₅)
      (tagRates (share K B j) (responseRate l) w j)) :
    ∃ z, AtHeight K l j w z ∧ CenteredOn p ψ z (scaleCap K l w j) := by
  choose z h using fun i => (r.analytic.earlier.now now i).point
  have lim (i : Fin n) :
      tagRates (roomAt K (j+1)) (growth l) w j i ≤ 2*entrySize K l w j i := by
    have e : roomAt K (j+1) ≤ roomAt K j := by
      rw [← consume K j]
      exact le_add_of_nonneg_right (by unfold incrementAt; positivity)
    refine le_trans ?_ (room_le a y l j i)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
      (pow_nonneg (by unfold growth; positivity) _)) (y i).le
  refine ⟨z,fun i => ?_,fun u e i => ?_⟩
  · have z₀ := h i 0 (by simpa using p.room.live.le)
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add ((r.incoming i).1.2 _) (z₀.trans (lim i)))
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (φ i (C₅ (expPoint p.t u))) _).trans ?_
    have v := (m.point i e).trans (share_le b a y l j i)
    have q := (h i u e).trans (lim i)
    exact (add_le_add v q).trans_eq (by unfold scaleCap; ring)

lemma CenteredOn.extended (m : CenteredOn p (averageMark U₁.cut s J₀ φ) z w)
    (h : J₀.Regular) (hs : 0 ≤ s) (valid : regularMarks φ) (e : Reenters p.t p.c Y₀) :
    ∀ i, ‖averageMark U₁.cut s J₀ φ i Y₀ - z i‖ ≤ w i := by
  obtain ⟨g,u,b,y⟩ := represented (p:=p) e
  intro i
  have a := U₁.closed (gauge_admitted (valid i).1 (valid i).2 h) hs
  have c := U₁.closed h.a hs
  unfold averageMark markedPush
  rw [← a.inv g Y₀,← c.inv g Y₀,y]
  exact m u b i

lemma CenteredOn.adjust (m : CenteredOn p (averageMark U₁.cut s J₀ φ) z w)
    (a : FullCost p q₅ (diffLift (averageMark U₁.cut s J₀ φ) φ C₅) w₁) :
    AtEach p q₅ (diffLift (recentered U₁ s J₀ φ z w) φ C₅) w₁ := by
  intro i
  obtain ⟨X,b,h⟩ := a i
  refine ⟨-z i,X,b,fun u e t => ?_⟩
  rw [h u e t]
  simp only [diffLift,recentered,truncateAt,if_pos (m u e i)]
  ring

#print axioms choose_center
#print axioms CenteredOn.extended
#print axioms CenteredOn.adjust

end YMCS.Marked.XJ.Match.Compatible
