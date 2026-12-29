import ViewShifts

/-!
# A local estimate on the new field minus its stationary value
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

def diffLift (ψ : Fin n → Field M → ℂ) (φ : Fin n → Field (Cells.fine l M) → ℂ)
    (C : Field M → Field (Cells.fine l M)) (i : Fin n) (U : Field M) :=
  ψ i U - φ i (C U)

def AtEach (p : Setup l τ k) (q : Fin n → Site M)
    (ψ : Fin n → Field M → ℂ) (w : Fin n → ℝ) :=
  ∀ i, Rated p (q i) (ψ i) (w i)

def SameCenter (p : Setup l τ k) (E : Branch l M β τ P₁)
    (C : Field M → Field (Cells.fine l M)) :=
  ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c →
    Equivalent (E.center (expPoint p.t u)) (C (expPoint p.t u))

lemma SameCenter.read (r : SameCenter p E₁ C₅)
    (e : GaugeFixed f) (b : ‖u₁‖ ≤ p.c) :
    f (C₅ (expPoint p.t u₁)) = f (E₁.center (expPoint p.t u₁)) := by
  obtain ⟨g,z⟩ := r u₁ b
  rw [z,e]

def FullCost (p : Setup l τ k) (q : Fin n → Site M)
    (ψ : Fin n → Field M → ℂ) (w : Fin n → ℝ) :=
  ∀ i, ∃ X : AbsoluteComposition.Series (AngleSlot M),
    SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (q i)) X ≤ w i ∧
    FieldSeries p.t p.c (ψ i) X

lemma FullCost.point (r : FullCost p q₅ ψ w) (i : Fin n) (b : ‖u₁‖ ≤ p.c) :
    ‖ψ i (expPoint p.t u₁)‖ ≤ w i := by
  obtain ⟨X,bill,reads⟩ := r i
  have a := unit_box (b.trans (chart_small p).le)
  exact (congrArg norm (reads _ b a).symm).trans_le
    ((Evaluation.contract _ _).trans ((boundNorm _ _).trans bill))

lemma price_defect (hl : 2 ≤ l.val)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : RecordedSource p B₁ E₁ ε J₀ U₁)
    (t : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (w₀ : regularMarks φ) (r : SameCenter p E₁ C₅)
    (a : 0 < K) (y : ∀ i, 0 < w i)
    (e : 1 ≤ B) (z : startingFloor p n B * (l.val:ℝ)^j ≤ β/l.val)
    (c : ChartFields p q₄ φ (fullSize K l w (j+1))) :
    FullCost p (parent l M ∘ q₄)
      (diffLift (averageMark U₁.cut (heat τ ε) J₀ φ) φ C₅)
      (tagRates (share K B j) (responseRate l) w j) := by
  intro i
  have u := full_pos a y l (j+1)
  obtain ⟨X,b,v⟩ := analytic_update hl h src t sq w₀ u c i
  refine ⟨fullSize K l w (j+1) i • X,?_,?_⟩
  · rw [scaleCost,abs_of_pos (u i)]
    exact (mul_le_mul_of_nonneg_left b (u i).le).trans (step_saving e a y z i)
  intro v₁ d k
  change Evaluation.test _ _ = _
  rw [map_smul]
  change fullSize K l w (j+1) i • evaluate _ X = _
  rw [v v₁ d k,Complex.real_smul]
  dsimp only [diffLift]
  rw [r.read (w₀ i).2 d,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (u i).ne')]

#print axioms SameCenter.read
#print axioms FullCost.point
#print axioms price_defect

end YMCS.Marked.XJ.Match.Compatible
