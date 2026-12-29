import BoundMean

/-!
# Exact identification of the one-field correction with a tagged integral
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


lemma exact_average (j : Fin n ↪ ι) (row : CountableRows.Row V₀ P₀)
    (slack : P₀.t < P₀.u)
    (hit : TagMoment.Support V₀ j tag) (hv : ∀ a, ‖v₀ a‖ ≤ 1)
    (z : Q.applyK s J₀.a Y₀ ≠ 0)
    (a : OnPacket Q s J₀ Y₀ φ w (Conditioned.product (ι:=ι) volume (P₀.δ/P₀.t))
      (TiltProduct.law (Conditioned.product volume (P₀.δ/P₀.t)) (TagMoment.density V₀ P₀ tag v₀))
      (fun i X => TagMoment.F V₀ P₀ tag v₀ i X + c₁ i))
    (i : Fin n) (f : Bounded (φ i)) (h : GaugeFixed (φ i)) :
    averageMark Q s J₀ φ i Y₀ - (w i:ℂ) * c₁ i =
      (w i:ℂ) * LocalTag.moment V₀ P₀ tag volume i v₀ := by
  let ν := Conditioned.product (ι:=ι) (volume : Measure Colour.Triple) (P₀.δ/P₀.t)
  let Z := TiltProduct.law ν (TagMoment.density V₀ P₀ tag v₀)
  have ma : (∫ X, TagMoment.density V₀ P₀ tag v₀ X ∂ν) ≠ 0 :=
    Rows.mass V₀ P₀ j tag v₀ row slack hit hv
  have hz : Integrable (TagMoment.density V₀ P₀ tag v₀) ν := by
    by_contra k
    exact ma (integral_undef k)
  have zi : Integrable Z ν := hz.div_const _
  have eq : (∫ X, Z X ∂ν) = 1 := by
    unfold Z TiltProduct.law
    rw [integral_div,div_self ma]
  have fi : Integrable (fun X => Z X * TagMoment.F V₀ P₀ tag v₀ i X) ν :=
    MarkedIntegral.times zi (TagMoment.finite V₀ P₀ tag v₀ row hv (some i))
  obtain ⟨U,id,marks⟩ := a
  rw [averageMark,id _ f h,mul_div_cancel_left₀ _ z]
  have e : (∫ X, Z X * φ i (U X) ∂ν) =
      (w i:ℂ) * ∫ X, Z X * (TagMoment.F V₀ P₀ tag v₀ i X + c₁ i) ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [marks i] with X k
    rw [k,mul_left_comm]
  rw [e,← mul_sub]
  simp only [mul_add]
  rw [integral_add fi (zi.mul_const _),integral_mul_const,eq,one_mul,add_sub_cancel_right]
  rfl

#print axioms exact_average

end YMCS.Marked.XJ.Match.Compatible
