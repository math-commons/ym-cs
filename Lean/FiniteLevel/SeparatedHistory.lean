import SeparatedCost
/-!
# Product transport for up to eight separated groups along actual signed cuts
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



namespace Separated


inductive Travel (δ : ℝ) :
    {i : ℕ} → {M : Shape} → {F : ℝ} → {Y : Field M → ℝ} → {I J : Laws M} →
    Ladder p γ ξ A₀ C ρ W₀ i F Y I J → StartMark n → (Fin n → Field M → ℂ) → Prop where
  | start {i : ℕ} {M : Shape} {F : ℝ} {Y : Field M → ℝ} {I J : Laws M}
      (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J) {f : Fin n → Field M → ℂ} {w : Fin n → ℝ}
      (ok : Incoming f w) : Travel δ path ⟨M,I,f⟩ f
  | push {j : ℕ} {M : Shape} {β ε : ℝ} {Y P : Field (Cells.fine l M) → ℝ}
      {I J : Laws (Cells.fine l M)} {B : Branch l M β τ Y} {E : Branch l M β τ P}
      {U : Comparison.Window l M}
      {old : Ladder p γ ξ A₀ C ρ W₀ j β Y I J}
      {he : 0 < ε} {rad : ε ≤ p.ε} {sq : β*ε^2 = (l.val:ℝ)}
      {hs : 0 ≤ heat τ ε}
      {form : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B E J U hs ∧ WilsonPast l τ β Y}
      {source : Slice.Continuation.ExactSource p.s₂ E p.t p.c ε p.ε J.a ∧ p.s₂.r = p.s₁.r ∧
        Slice.Continuation.Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E U}
      {ad : Forest.Forward U.cut p.r₀ p.r₀}
      {loss : EdgeToll p ρ j β J U.cut hs}
      {here : GridReceipt p γ ξ A₀ C ρ (j+1) (β/l.val) W₀
        (I.out (Comparison.Cut.whole l M) hs) (J.out U.cut hs)}
      {t : StartMark n} {f : Fin n → Field (Cells.fine l M) → ℂ}
      {g : Fin n → Field M → ℂ} {w : Fin n → ℝ} {loc : Fin n → Site (Cells.fine l M)}
      (past : Travel δ old t f)
      (pos : ∀ a, 0 < w a) (cap : ∀ a, w a ≤ exp (δ*(β/l.val)/16))
      (left : Incoming f w) (right : Incoming g w)
      (locality : ChartFields p loc f w) (space : SpacedAt p loc (2*δ*(β/l.val)))
      (one : ∀ V : Field M, Forest.flat p.r₀ V → Singles U.cut (heat τ ε) J V f g) :
      Travel δ (.step old he rad sq hs form source ad loss here) t g

variable {t : StartMark n}

lemma Travel.bounded (a : Travel δ path t ψ) (j : Fin n) : Bounded (ψ j) := by
  have aux {M : Shape} {g : Fin n → Field M → ℂ} {w : Fin n → ℝ}
      (e : Incoming g w) : Bounded (g j) := by
    exact ⟨(e j).1.1, |w j|, abs_nonneg _, fun U => ((e j).1.2 U).trans (le_abs_self _)⟩
  cases a with
  | start _ ok => exact aux ok
  | push _ _ _ _ ok _ _ _ => exact aux ok

#print axioms Travel.bounded

end Separated
end YMCS.Marked.XJ.Match.Compatible
