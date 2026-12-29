import AttachEstimate

/-!
# The physical packet from ordinary rows on the original modes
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

set_option maxHeartbeats 950000 in
theorem join_rows [LinearOrder (Free l M)]
    (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (t : 0 < ε) (b : ‖u₁‖ ≤ p.c)
    (g : Frames M) (y : Torus.rotate g Y₀ = expPoint p.t u₁)
    (T : CoreForm E₁ p.t u₁)
    (s : Spare P₀) (r : CountableRows.Row V' P₀)
    (a : Plain V' (Slice.anchor l M) D' v' σ)
    (m : Small W' P₀) (e : Placed W' a' (Slice.anchor l M) q' d' w' σ)
    (apart : ∀ i j, i ≠ j → R ≤ dist (q' i) (q' j))
    (hs : 0 ≤ σ) (hr : 0 ≤ R) (hd : d ≤ σ*R)
    (size : ∀ i, ‖c₁ i‖ ≤ 1) (temp : P₀.t = ε) (width : P₀.δ = p.ε)
    (valid : Incoming φ w) (nn : ∀ i, 0 ≤ w i)
    (org : signedPacket T J₀.a ε (p.ε/ε) 0 ≠ 0)
    (scale : ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε), signedPacket T J₀.a ε (p.ε/ε) X =
      signedPacket T J₀.a ε (p.ε/ε) 0 * Complex.exp (∑' i, v' i * V'.term P₀ X i))
    (field : ∀ i, ∀ X ∈ Gibbs.box (Free l M) (p.ε/ε),
      φ i (Comparison.displaced T ε X) =
        (w i:ℂ) * (separate W' a' P₀ w' i X + c₁ i)) :
    TaggedAt U₁.cut (heat τ ε) J₀ Y₀ φ w d ∧
    ∀ i, ‖averageMark U₁.cut (heat τ ε) J₀ φ i Y₀ - (w i:ℂ) * c₁ i‖ ≤ w i * bill p.ε ε := by
  have rad : P₀.δ/P₀.t = p.ε/ε := by rw [temp,width]
  letI : LinearOrder (Free l M ⊕ Fin n) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have sym : OnPacket U₁.cut (heat τ ε) J₀ Y₀ φ w
      (Conditioned.product (ι:=Free l M ⊕ Fin n) volume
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
  have geo := spaced _ _ _ _ _ _ _ _ _ _ a e R apart
  have cost := attached_cost _ _ _ _ _ _ _ _ _ _ a e
  have row := attach_row V' W' a' P₀ s r m
  refine ⟨.chart volume (Rows.attach V' W' a') (Rows.twice P₀ s) Rows.right (idTag a')
    (Sum.elim v' w') c₁ (Sum.elim (Slice.anchor l M) q') (Sum.elim D' d') σ R Slice.triple_dim
    row (still_open _ s) (Rows.support _ _ _) geo hs hr cost size hd sym,?_⟩
  have z : U₁.cut.applyK (heat τ ε) J₀.a Y₀ ≠ 0 := by
    rw [← (U₁.closed h.read.regular.a hε).inv g Y₀,y]
    exact chart_live h b
  have one := (RootError.disk (TagStep.from_unit (Rows.attach V' W' a') (Sum.elim v' w')
    cost ∅) hs geo.nn).1
  intro i
  refine (controlled_mean Rows.right row (still_open _ s) (Rows.support _ _ _)
    one z sym valid nn i).trans (mul_le_mul_of_nonneg_left ?_ (nn i))
  unfold bill
  rw [← temp,← width]
  exact uniform_disk _ s

#print axioms join_rows

end YMCS.Marked.XJ.Match.Compatible
