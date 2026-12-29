import HighTest

/-!
# Carrying only ordinary rows through the actual sequence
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


inductive RowPath (κ G₀ δ : ℝ) (w : Fin n → ℝ) :
    {i : ℕ} → {M : Shape} → {F : ℝ} → {Y : Field M → ℝ} → {I J : Laws M} →
    Ladder p γ ξ A₀ C ρ W₀ i F Y I J → ℕ → StartMark n → (Fin n → Field M → ℂ) → Prop where
  | start {i : ℕ} {M : Shape} {F : ℝ} {Y : Field M → ℝ} {I J : Laws M}
      (path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J) (h : ℕ) {f : Fin n → Field M → ℂ}
      (ok : Incoming f (tagRates κ G₀ w h)) :
      RowPath κ G₀ δ w path h ⟨M,I,f⟩ f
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
      (past : RowPath κ G₀ δ w old (h+1) t f)
      (rows : AnalyticStep p E ε f (tagRates κ G₀ w (h+1)) (tagRates κ G₀ w h) (2*δ*(β/l.val))) :
      RowPath κ G₀ δ w (.step old he rad sq hs form source ad loss here) h t
        (transferred U.cut (heat τ ε) J f (tagRates κ G₀ w h))

theorem RowPath.carries (r : RowPath κ G₀ δ w path q t ψ) (a : 0 ≤ κ) (b : 0 ≤ G₀)
    (nn : ∀ i, 0 ≤ w i) {m : ℕ} (s : Inner p m) (z : Forest.Tall m M) :
    Carries κ G₀ δ w path q t ψ := by
  induction r with
  | start p j h => exact .start p j h
  | @push j M β ε Y P I J B E U old he rad sq hs form source ad loss here q t f past rows ih =>
    have v : Forest.Tall m (Cells.fine l M) :=
      fun i => (z i).trans (Nat.le_mul_of_pos_left _ l.pos)
    have g := ih v
    have u := tagRates_pos a b nn (q+1)
    exact .push g (incoming_next U hs form.1.read.regular g.current u (tagRates_pos a b nn q))
      (rows_step form.1 source.1 he (s M z) g.current u rows.rows)

#print axioms RowPath.carries

end YMCS.Marked.XJ.Match.Compatible
