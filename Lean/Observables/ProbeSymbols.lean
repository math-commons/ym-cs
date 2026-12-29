import ProbeModes

/-!
# Exact identities on the closed real box suffice for the physical chart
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


structure Symbols (T : Form (Slice.bare l M τ D₃ Y₀ Y₁)) (ε r : ℝ)
    (J : Laws (Cells.fine l M)) (φ : Fin n → Field (Cells.fine l M) → ℂ) (w : Fin n → ℝ)
    (V : Vertices.Input ι 𝒜 Colour.Triple ℂ) (P : Vertices.Parameters)
    (tag : 𝒜 → Option (Fin n)) (v : 𝒜 → ℂ) (c : Fin n → ℂ) (e : Slice.Free l M ↪ ι) : Prop where
  radius : P.δ/P.t = r
  scale : ∃ z : ℂ, z ≠ 0 ∧ ∀ X ∈ Gibbs.box ι r,
    signedPacket T J.a ε r (X ∘ e) = z * TagMoment.density V P tag v X
  field : ∀ i, ∀ X ∈ Gibbs.box ι r,
    φ i (Comparison.displaced T ε (X ∘ e)) = (w i:ℂ) * (TagMoment.F V P tag v i X + c i)

omit [LinearOrder ι] [Countable 𝒜] in
theorem symbol_packet (h : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ B₁ E₁ J₀ U₁ hε)
    (t : 0 < ε) (b : ‖u₁‖ ≤ p.c)
    (g : Frames M) (y : Torus.rotate g Y₀ = expPoint p.t u₁)
    (T : CoreForm E₁ p.t u₁)
    (z : Symbols T ε (p.ε/ε) J₀ φ w V₀ P₀ tag v₀ c₁ e₀) :
    OnPacket U₁.cut (heat τ ε) J₀ Y₀ φ w
      (Conditioned.product (ι:=ι) volume (P₀.δ/P₀.t))
      (TiltProduct.law (Conditioned.product volume (P₀.δ/P₀.t))
        (TagMoment.density V₀ P₀ tag v₀))
      (fun i X => TagMoment.F V₀ P₀ tag v₀ i X + c₁ i) := by
  rw [z.radius]
  have a := div_pos p.room.scale t
  refine ⟨fun X => Comparison.displaced T ε (X ∘ e₀),fun f q x => ?_,fun i => ?_⟩
  · obtain ⟨m,e,k⟩ := z.scale
    rw [chart_probe h t b g y T q x]
    exact congrArg (_ * ·) (mode_normalized a e₀
      (fun X => f (Comparison.displaced T ε X)) _ _ m e k)
  · exact (Gibbs.cube (I:=ι) (volume : Measure Colour.Triple) a).full.mono (z.field i)

#print axioms symbol_packet

end YMCS.Marked.XJ.Match.Compatible
