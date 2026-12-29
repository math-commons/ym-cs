import ViewInterval

/-!
# Joining the scalar choice, stationary bound and signed integration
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


structure StageData (p : Setup l τ k) (E : Branch l M β τ P₁)
    (q : Fin n → Site (Cells.fine l M)) (C : Field M → Field (Cells.fine l M))
    (V : Set (View n M)) (j : ℕ) (B δ : ℝ) : Prop where
  now : currentView (parent l M ∘ q) j ∈ V
  center : SameCenter p E C
  decay : DecayAlong p (parent l M ∘ q) C V j B
  distance : SpacedAt p q (2*δ*(β/l.val))
  floor : startingFloor p n B * (l.val:ℝ)^j ≤ β/l.val

set_option maxHeartbeats 1000000 in
theorem step_budget (e : 2 ≤ l.val) (a : 0 < K) (y : ∀ i, 0 < w i) (b : 1 ≤ B)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : RecordedSource p B₁ E₁ ε J₀ U₁) (t : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (data : StageData p E₁ q₄ C₅ V₅ j B δ)
    (inside : ∀ U : Field M, Forest.flat p.r₀ U → Reenters p.t p.c U)
    (r : InBudget p K w (j+1) (before V₅ C₅ q₄ j) φ) :
    ∃ ψ : Fin n → Field M → ℂ, InBudget p K w j V₅ ψ ∧
      ∀ z : Fin n → ℂ, AllowedShift K l w j z →
      ∃ u : Fin n → ℂ, AllowedShift K l w (j+1) u ∧
        ConditionalStep U₁.cut (heat τ ε) p.r₀ J₀ (shifted φ u) (shifted ψ z)
          (fullSize K l w (j+1)) (2*δ*(β/l.val)) := by
  have budget := r.price (q₅:=q₄) (Set.mem_insert _ _) a y
  have paid := price_defect e h src t sq r.incoming.regular data.center a y b data.floor budget
  obtain ⟨z₀,sz,small⟩ := choose_center a y b data.now r paid
  have ok := recentered_ok (z:=z₀) (U₁:=U₁) hε h.read.regular r.incoming.regular
    (fun i => show 0 ≤ scaleCap K l w j i from mul_nonneg (by norm_num) (base_pos a y l j i).le)
  refine ⟨_,advance e a y b data.decay r ok (small.adjust paid),?_⟩
  intro z hz
  have both := scalar_total e a y sz hz
  refine ⟨z₀+z,both,fun V hv => ?_⟩
  have x := inside V hv
  exact ⟨recentered_singles hε r.incoming.regular (cut_live h x)
      (small.extended h.read.regular hε r.incoming.regular x) z,
    (budget.translate _).tagged h src t (full_pos a y _ _) (r.shifted_ok both a y)
      data.distance x⟩

#print axioms step_budget

end YMCS.Marked.XJ.Match.Compatible
