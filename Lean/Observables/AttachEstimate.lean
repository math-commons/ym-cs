import AttachMean
import AttachGeometry
import ProbeSymbols

/-!
# Size of the correction to evaluation at the stationary field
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


def averageMark (Q : Comparison.Cut l M) (s : ℝ) (J : Laws (Cells.fine l M))
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (i : Fin n) (V : Field M) :=
  markedPush Q s J (φ i) V / Q.applyK s J.a V

def bill (δ ε : ℝ) := (1048576 * ε / δ)^2


lemma controlled_mean (j : Fin n ↪ ι) (row : CountableRows.Row V₀ P₀)
    (slack : P₀.t < P₀.u)
    (hit : TagMoment.Support V₀ j tag) (hv : ∀ a, ‖v₀ a‖ ≤ 1)
    (z : Q.applyK s J₀.a Y₀ ≠ 0)
    (a : OnPacket Q s J₀ Y₀ φ w (Conditioned.product (ι:=ι) volume (P₀.δ/P₀.t))
      (TiltProduct.law (Conditioned.product volume (P₀.δ/P₀.t)) (TagMoment.density V₀ P₀ tag v₀))
      (fun i X => TagMoment.F V₀ P₀ tag v₀ i X + c₁ i))
    (e : Incoming φ w) (u : ∀ i, 0 ≤ w i) (i : Fin n) :
    ‖averageMark Q s J₀ φ i Y₀ - (w i:ℂ) * c₁ i‖ ≤ w i * (P₀.t/P₀.u)^2 := by
  rw [averageMark,a.one e u i,mul_div_cancel_left₀ _ z,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (u i)]
  exact mul_le_mul_of_nonneg_left (Rows.shifted_moment V₀ P₀ j tag v₀ row slack hit hv i (c₁ i))
    (u i)

lemma bill_eq (t : 0 < ε) (sq : β*ε^2 = (l.val:ℝ)) :
    bill p.ε ε = (1048576 / p.ε)^2 / (β/l.val) := by
  have hb : 0 < β := pos_of_mul_pos_left (sq.trans_gt (by positivity)) (sq_nonneg _)
  unfold bill
  rw [div_div_eq_mul_div,← sq]
  field_simp

#print axioms controlled_mean
#print axioms bill_eq

end YMCS.Marked.XJ.Match.Compatible
