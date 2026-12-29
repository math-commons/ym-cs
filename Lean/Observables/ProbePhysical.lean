import ProbeChart

/-!
# Every flat output has a nonvanishing signed conditional chart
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


lemma represented {V : Field M} (q : Reenters p.t p.c V) :
    ∃ (a : Frames M) (u : Slice.AngleSlot M → ℝ), ‖u‖ ≤ p.c ∧
      Torus.rotate a V = expPoint p.t u := by
  obtain ⟨_,⟨u,b,rfl⟩,g,y⟩ := q
  exact ⟨g,u,by simpa using b,y.symm⟩

lemma chart_live (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (b : ‖u₁‖ ≤ p.c) :
    U₁.cut.applyK (heat τ ε) J₀.a (expPoint p.t u₁) ≠ 0 :=
  (h.live Forest.LawIndex.signed).2 _ (b.trans_lt p.room.strict)

lemma cut_live (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (q : Reenters p.t p.c Y₀) : U₁.cut.applyK (heat τ ε) J₀.a Y₀ ≠ 0 := by
  obtain ⟨g,u,b,y⟩ := represented (p:=p) q
  rw [← (U₁.closed h.read.regular.a hε).inv g Y₀,y]
  exact chart_live h b

lemma chart_probe (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (t : 0 < ε) (b : ‖u₁‖ ≤ p.c)
    (g : Frames M) (y : Torus.rotate g Y₀ = expPoint p.t u₁)
    (T : CoreForm E₁ p.t u₁) (q : Bounded f) (x : GaugeFixed f) :
    markedPush U₁.cut (heat τ ε) J₀ f Y₀ =
    U₁.cut.applyK (heat τ ε) J₀.a Y₀ *
      ∫ X, TiltProduct.law (Conditioned.product volume (p.ε/ε))
        (signedPacket T J₀.a ε (p.ε/ε)) X * f (Comparison.displaced T ε X)
        ∂Conditioned.product volume (p.ε/ε) := by
  have z : markedPush U₁.cut (heat τ ε) J₀ f (Torus.rotate g Y₀) =
      markedPush U₁.cut (heat τ ε) J₀ f Y₀ :=
    (U₁.closed (gauge_admitted q x h.read.regular) hε).inv g Y₀
  rw [← z,← (U₁.closed h.read.regular.a hε).inv g Y₀,y]
  exact normalized_signed (h.window.cut _ b T).1 t (div_pos p.room.scale t) q x
    h.read.regular (chart_live h b)

#print axioms represented
#print axioms chart_live
#print axioms cut_live
#print axioms chart_probe

end YMCS.Marked.XJ.Match.Compatible
