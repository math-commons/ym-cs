import PacketTail

/-!
# Transport information on the actual nested sequence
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


structure StartMark (n : ℕ) where
  grid : Shape
  law : Laws grid
  fields : Fin n → Field grid → ℂ

def StartMark.read (t : StartMark n) := raw t.law t.fields

inductive Carries (κ G₀ δ : ℝ) (w : Fin n → ℝ) :
    {i : ℕ} → {M : Shape} → {F : ℝ} → {Y : Field M → ℝ} → {I J : Laws M} →
    Ladder p γ ξ A₀ C ρ W₀ i F Y I J → ℕ → StartMark n → (Fin n → Field M → ℂ) → Prop where
  | start {i : ℕ} {M : Shape} {F : ℝ} {Y : Field M → ℝ} {I J : Laws M}
      (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J) (h : ℕ) {f : Fin n → Field M → ℂ}
      (ok : Incoming f (tagRates κ G₀ w h)) :
      Carries κ G₀ δ w path h ⟨M,I,f⟩ f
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
      {h : ℕ} {t : StartMark n} {f : Fin n → Field (Cells.fine l M) → ℂ}
      {g : Fin n → Field M → ℂ}
      (past : Carries κ G₀ δ w old (h+1) t f)
      (ok : Incoming g (tagRates κ G₀ w h))
      (mix : ConditionalStep U.cut (heat τ ε) p.r₀ J f g (tagRates κ G₀ w (h+1))
        (2*δ*(β/l.val))) :
      Carries κ G₀ δ w (.step old he rad sq hs form source ad loss here) h t g

variable {t : StartMark n}

lemma Carries.current (r : Carries κ G₀ δ w path q t ψ) :
    Incoming ψ (tagRates κ G₀ w q) := by
  cases r with
  | start _ _ ok => exact ok
  | push _ ok _ => exact ok

#print axioms Carries.current

end YMCS.Marked.XJ.Match.Compatible
