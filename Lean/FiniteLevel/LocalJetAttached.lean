import TaylorIdentity
import LocalJetCompact

/-!
# Transfer both insertions through an actual attached chart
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

set_option maxHeartbeats 950000 in
open YMCS.Curvature.Jet in
theorem exact_pair_attached [LinearOrder (Free l M)]
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (t : 0 < ε) (b : ‖u₁‖ ≤ p.c)
    (g : Frames M) (y : Torus.rotate g Y₀ = expPoint p.t u₁)
    (T : CoreForm E₁ p.t u₁)
    (s : Spare P₀) (r : CountableRows.Row V' P₀)
    (m : Rows.Small W' P₀) (hu : ∀ i, ‖v' i‖ ≤ 1) (hv : ∀ i, ‖w' i‖ ≤ 1)
    (temp : P₀.t = ε) (width : P₀.δ = p.ε)
    (ok : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (org : signedPacket T J₀.a ε (p.ε/ε) 0 ≠ 0)
    (scale : ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε), signedPacket T J₀.a ε (p.ε/ε) X =
      signedPacket T J₀.a ε (p.ε/ε) 0 * Complex.exp (∑' i, v' i * V'.term P₀ X i))
    (field : ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
      φ i (Comparison.displaced T ε X) =
        (w i:ℂ) * (separate W' a' P₀ w' i X + c₁ i)) :
    pairAverage U₁.cut (heat τ ε) J₀ φ Y₀ = (w 0:ℂ) * (w 1:ℂ) *
      let V := Rows.attach V' W' a'
      let P := Rows.twice P₀ s
      let tag := idTag a'
      let v := Sum.elim v' w'
      connected (Conditioned.product (ι:=Free l M ⊕ Fin 2) volume (P.δ/P.t))
        (TagMoment.density V P tag v) (TagMoment.F V P tag v 0) (TagMoment.F V P tag v 1) := by
  have rad : P₀.δ/P₀.t = p.ε/ε := by rw [temp,width]
  letI : LinearOrder (Free l M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have sym : OnPacket U₁.cut (heat τ ε) J₀ Y₀ φ w
      (Conditioned.product (ι:=Free l M ⊕ Fin 2) volume
        ((Rows.twice P₀ s).δ/(Rows.twice P₀ s).t))
      (TiltProduct.law (Conditioned.product volume ((Rows.twice P₀ s).δ/(Rows.twice P₀ s).t))
        (TagMoment.density (Rows.attach V' W' a') (Rows.twice P₀ s) (idTag a') (Sum.elim v' w')))
      (fun i X => TagMoment.F (Rows.attach V' W' a') (Rows.twice P₀ s) (idTag a')
        (Sum.elim v' w') i X + c₁ i) := by
    refine symbol_packet h t b g y T (e₀:=Rows.left) ⟨rad,⟨_,org,?_⟩,?_⟩
    · intro X hx
      rw [unchanged]
      exact scale _ (fun i => hx (Rows.left i))
    · intro i X hx
      rw [one_tag]
      exact field i _ (fun j => hx (Rows.left j))
  have z : U₁.cut.applyK (heat τ ε) J₀.a Y₀ ≠ 0 := by
    rw [← (U₁.closed h.read.regular.a hε).inv g Y₀,y]
    exact chart_live h b
  have one : ∀ i, ‖Sum.elim v' w' i‖ ≤ 1 := by
    rintro (i|i)
    · exact hu i
    · exact hv i
  exact exact_pair Rows.right (attach_row V' W' a' P₀ s r m) (still_open _ s)
    (Rows.support _ _ _) one z sym ok

#print axioms exact_pair_attached

end YMCS.Marked.XJ.Match.Compatible
