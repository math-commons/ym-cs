import TaylorAverage
import LocalJetShift

/-!
# Conditional compact covariance with the exact signed denominator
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



open YMCS.Curvature.Jet

def pairAverage (Q : Comparison.Cut l M) (s : ℝ) (J : Laws (Cells.fine l M))
    (φ : Fin 2 → Field (Cells.fine l M) → ℂ) (V : Field M) :=
  markedPush Q s J (sampleWord φ univ) V / Q.applyK s J.a V -
    averageMark Q s J φ 0 V * averageMark Q s J φ 1 V

lemma packet_all (p : OnPacket Q s J₀ Y₀ φ w ν Z₀ L₀) (e : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (T : Finset (Fin 2)) :
    markedPush Q s J₀ (sampleWord φ T) Y₀ =
      Q.applyK s J₀.a Y₀ * (((∏ i ∈ T, w i:ℝ):ℂ) * ∫ X, Z₀ X * ∏ i ∈ T, L₀ i X ∂ν) := by
  obtain ⟨U,h,k⟩ := p
  have a := bounded_all (fun i => (e i).1) T
  have b : GaugeFixed (sampleWord φ T) := fun g X => prod_congr rfl (fun i _ => (e i).2 g X)
  rw [h (sampleWord φ T) a b]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr k] with X hx
  simp only [sampleWord,hx,prod_mul_distrib,Complex.ofReal_prod]
  ring

lemma packet_one (p : OnPacket Q s J₀ Y₀ φ w ν Z₀ L₀) (e : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i))
    (i : Fin 2) :
    markedPush Q s J₀ (φ i) Y₀ =
      Q.applyK s J₀.a Y₀ * ((w i:ℂ) * ∫ X, Z₀ X * L₀ i X ∂ν) := by
  have t := packet_all p e {i}
  rw [show sampleWord φ {i} = φ i by funext V; simp [sampleWord]] at t
  simpa only [prod_singleton] using t

theorem exact_pair (j : Fin 2 ↪ ι) (row : CountableRows.Row V₀ P₀)
    (slack : P₀.t < P₀.u)
    (hit : TagMoment.Support V₀ j tag) (hv : ∀ a, ‖v₀ a‖ ≤ 1)
    (z : Q.applyK s J₀.a Y₀ ≠ 0)
    (a : OnPacket Q s J₀ Y₀ φ w (Conditioned.product (ι:=ι) volume (P₀.δ/P₀.t))
      (TiltProduct.law (Conditioned.product volume (P₀.δ/P₀.t)) (TagMoment.density V₀ P₀ tag v₀))
      (fun i X => TagMoment.F V₀ P₀ tag v₀ i X + c₁ i))
    (e : ∀ i, Bounded (φ i) ∧ GaugeFixed (φ i)) :
    pairAverage Q s J₀ φ Y₀ = (w 0:ℂ) * (w 1:ℂ) *
      connected (Conditioned.product (ι:=ι) volume (P₀.δ/P₀.t))
        (TagMoment.density V₀ P₀ tag v₀) (TagMoment.F V₀ P₀ tag v₀ 0)
        (TagMoment.F V₀ P₀ tag v₀ 1) := by
  have ma := Rows.mass V₀ P₀ j tag v₀ row slack hit hv
  rw [← connected_shift (A:=TagMoment.F V₀ P₀ tag v₀ 0) (B:=TagMoment.F V₀ P₀ tag v₀ 1)
    (TagMoment.finite V₀ P₀ tag v₀ row hv (some 0))
    (TagMoment.finite V₀ P₀ tag v₀ row hv (some 1)) ma (c₁ 0) (c₁ 1)]
  rw [pairAverage,averageMark,averageMark,packet_all a e,packet_one a e,packet_one a e,
    mul_div_cancel_left₀ _ z,mul_div_cancel_left₀ _ z,mul_div_cancel_left₀ _ z]
  simp only [Fin.prod_univ_two,Complex.ofReal_mul,connected,tiltMean]
  ring

#print axioms exact_pair

end YMCS.Marked.XJ.Match.Compatible
