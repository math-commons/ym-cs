import LiftUpdate
import LocalJetPairUpdate

/-!
# Fine to coarse covariance of two actual compact probes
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

variable {φ : Fin 2 → Field (Cells.fine l M) → ℂ}
  {ψ : Fin 2 → Field M → ℂ} {w : Fin 2 → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin 2 → Ω → ℂ}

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
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin 2)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin 2 → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin 2} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin 2 → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin 2 → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin 2 → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

variable {q₅ : Fin 2 → Site M} {w₁ : Fin 2 → ℝ}
variable {L₅ : TwoFields.LiftRows l M (AngleSlot M)}

open Metric

lemma pair_home_bound {m H : ℝ} (s : Scale l m H)
    (x : Site (Cells.fine l M)) (X : AbsoluteComposition.Series (AngleSlot M)) :
    cost (siteCost s.r s.disk.data.pos.le (parent l M x)) X ≤ exp (3*s.r) *
      cost (BoundMarks.sitePrice (TwoFields.corners l M) s.r x s.disk.data.pos.le) X := by
  have t := SpatialCost.converges (BoundMarks.sitePrice (TwoFields.corners l M) s.r x s.disk.data.pos.le) X
  unfold SpatialCost.cost
  rw [← tsum_mul_left]
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (t.mul_left _)
  intro j
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [siteCost,BoundMarks.sitePrice,RowSubstitution.w,← exp_add,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (home_diameter l x j.support) s.disk.data.pos.le).trans ?_
  rw [mul_add,mul_comm s.r 3]

set_option maxHeartbeats 1200000 in
theorem pair_analytic (hl : 2 ≤ l.val)
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (src : ExactSource p.s₂ E₁ p.t p.c ε p.ε J₀.a ∧ p.s₂.r = p.s₁.r ∧
        Slice.Continuation.Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B₁ E₁ U₁)
    (t : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (valid : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i)) (pos : ∀ i, 0 < w i)
    (y : ChartFields p q₄ φ w) :
    ∃ X : AbsoluteComposition.Series (AngleSlot M),
      SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (parent l M (q₄ 0))) X ≤
        4 * exp (-((rateOut p.s₂ - p.s₂.r) * dist (scaledSite l (q₄ 1)) (scaledSite l (q₄ 0)))) *
          (correctionPrice p / (β/l.val)) ∧
      FieldSeries p.t p.c (fun V => pairAverage U₁.cut (heat τ ε) J₀ φ V /
        ((w 0:ℂ) * (w 1:ℂ))) X := by
  obtain ⟨L,lift⟩ := src.2.2.coordinates t p.room.live src.2.1
  obtain ⟨D,g⟩ := y.joint lift h.window.forms t pos (fun i => (valid i).2)
  obtain ⟨X,a,r⟩ := pair_update hl h src.1 t valid g
  refine ⟨X,?_,fun u b k => ?_⟩
  · rw [bill_eq t sq] at a
    exact (pair_home_bound p.s₂ _ _).trans ((mul_le_mul_of_nonneg_left a (exp_pos _).le).trans_eq
      (by unfold correctionPrice; ring))
  dsimp only
  rw [r u b k,mul_div_cancel_left₀ _ (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (pos 0).ne') (Complex.ofReal_ne_zero.mpr (pos 1).ne'))]

#print axioms pair_home_bound
#print axioms pair_analytic

end YMCS.Marked.XJ.Match.Compatible
