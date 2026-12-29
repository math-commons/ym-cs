import PushTrace
import TagMoment

/-!
# Insertions on a high-mode chart at a fixed output field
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


def GaugeFixed (g : Field M → ℂ) := ∀ a U, g (Torus.rotate a U) = g U

def sampleWord (φ : Fin n → Field M → ℂ) (T : Finset (Fin n)) (U : Field M) :=
  ∏ i ∈ T, φ i U

def Incoming (φ : Fin n → Field M → ℂ) (w : Fin n → ℝ) :=
  ∀ i, PricedField (w i) (φ i) ∧ GaugeFixed (φ i)

lemma Incoming.word (p : Incoming φ w) (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n)) :
    PricedField (∏ i ∈ T, w i) (sampleWord φ T) ∧ GaugeFixed (sampleWord φ T) := by
  have h : ∀ i, Bounded (φ i) := fun i => ⟨(p i).1.1,w i,u i,(p i).1.2⟩
  refine ⟨⟨(bounded_all h T).meas,fun U => ?_⟩,fun g U => ?_⟩
  · rw [sampleWord,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (p i).1.2 U)
  · exact prod_congr rfl (fun i _ => (p i).2 g U)

def OnPacket (Q : Comparison.Cut l M) (s : ℝ) (J : Laws (Cells.fine l M)) (Y : Field M)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (w : Fin n → ℝ)
    (ν : Measure Ω) (Z : Ω → ℂ) (L : Fin n → Ω → ℂ) :=
  ∃ U : Ω → Field (Cells.fine l M),
    (∀ f : Field (Cells.fine l M) → ℂ, Bounded f → GaugeFixed f →
      markedPush Q s J f Y = Q.applyK s J.a Y * ∫ X, Z X * f (U X) ∂ν) ∧
    ∀ i, ∀ᵐ X ∂ν, φ i (U X) = (w i:ℂ) * L i X

lemma OnPacket.all (p : OnPacket Q s J₀ Y₀ φ w ν Z₀ L₀) (e : Incoming φ w)
    (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n)) :
    markedPush Q s J₀ (sampleWord φ T) Y₀ =
      Q.applyK s J₀.a Y₀ * (((∏ i ∈ T, w i:ℝ):ℂ) * ∫ X, Z₀ X * ∏ i ∈ T, L₀ i X ∂ν) := by
  obtain ⟨U,h,k⟩ := p
  obtain ⟨a,b⟩ := e.word u T
  rw [h _ ⟨a.1,_,prod_nonneg (fun i _ => u i),a.2⟩ b]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr k] with X hx
  simp only [sampleWord,hx,prod_mul_distrib,Complex.ofReal_prod]
  ring

lemma OnPacket.one (p : OnPacket Q s J₀ Y₀ φ w ν Z₀ L₀) (e : Incoming φ w)
    (u : ∀ i, 0 ≤ w i) (i : Fin n) :
    markedPush Q s J₀ (φ i) Y₀ =
      Q.applyK s J₀.a Y₀ * ((w i:ℂ) * ∫ X, Z₀ X * L₀ i X ∂ν) := by
  have t := p.all e u {i}
  rw [show sampleWord φ {i} = φ i by funext V; simp [sampleWord]] at t
  simpa only [prod_singleton] using t

def Singles (Q : Comparison.Cut l M) (s : ℝ) (J : Laws (Cells.fine l M)) (Y : Field M)
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (ψ : Fin n → Field M → ℂ) :=
  ∀ i, markedPush Q s J (φ i) Y = ψ i Y * Q.applyK s J.a Y

lemma OnPacket.factor (p : OnPacket Q s J₀ Y₀ φ w ν Z₀ L₀) (e : Incoming φ w)
    (u : ∀ i, 0 ≤ w i) (q : Singles Q s J₀ Y₀ φ ψ) (T : Finset (Fin n))
    (a : ‖(∫ X, Z₀ X * ∏ i ∈ T, L₀ i X ∂ν) - ∏ i ∈ T, ∫ X, Z₀ X * L₀ i X ∂ν‖ ≤ δ) :
    ‖markedPush Q s J₀ (sampleWord φ T) Y₀ - sampleWord ψ T Y₀ * Q.applyK s J₀.a Y₀‖ ≤
      ((∏ i ∈ T, w i)*δ) * ‖Q.applyK s J₀.a Y₀‖ := by
  rw [p.all e u]
  by_cases z : Q.applyK s J₀.a Y₀ = 0
  · simp [z]
  have o (i : Fin n) :
      ψ i Y₀ = (w i:ℂ) * ∫ X, Z₀ X * L₀ i X ∂ν := by
    apply mul_left_cancel₀ z
    rw [← p.one e u,mul_comm,← q]
  rw [sampleWord]
  simp only [o,prod_mul_distrib,Complex.ofReal_prod]
  rw [mul_comm _ (Q.applyK s J₀.a Y₀),← mul_sub,← mul_sub,norm_mul,norm_mul,
    ← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (prod_nonneg (fun i _ => u i)),mul_comm _ ‖Q.applyK s J₀.a Y₀‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a (prod_nonneg (fun i _ => u i))) (norm_nonneg _)

#print axioms Incoming.word
#print axioms OnPacket.all
#print axioms OnPacket.one
#print axioms OnPacket.factor

end YMCS.Marked.XJ.Match.Compatible
