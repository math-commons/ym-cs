import PacketTests

/-!
# Change of variables for every bounded invariant probe in the physical signed chart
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


lemma gauge_admitted (b : Bounded f) (x : GaugeFixed f) (h : J₀.Regular) :
    Slice.Admitted (fun U => f U*J₀.a U) :=
  ⟨b.meas.mul h.a.meas,bounded_int J₀ b,fun g U => by rw [x g U,h.a.inv]⟩

lemma marked_signed (j : Identifies U₁ T₃ ε r) (a : 0 < ε) (e : 0 < r)
    (b : Bounded f) (x : GaugeFixed f) (h : J₀.Regular) :
    markedPush U₁.cut (heat τ ε) J₀ f Y₀ =
      ∫ X, signedPacket T₃ J₀.a ε r X * f (Comparison.displaced T₃ ε X)
        ∂Conditioned.product volume r := by
  rw [markedPush,signed_integral T₃ _ j a e (gauge_admitted b x h)]
  apply integral_congr_ae
  filter_upwards with X
  rw [signed_value,signed_value]
  ring

lemma normalized_signed (j : Identifies U₁ T₃ ε r) (a : 0 < ε) (e : 0 < r)
    (b : Bounded f) (x : GaugeFixed f) (h : J₀.Regular)
    (nz : U₁.cut.applyK (heat τ ε) J₀.a Y₀ ≠ 0) :
    markedPush U₁.cut (heat τ ε) J₀ f Y₀ =
    U₁.cut.applyK (heat τ ε) J₀.a Y₀ *
      ∫ X, TiltProduct.law (Conditioned.product volume r)
        (signedPacket T₃ J₀.a ε r) X * f (Comparison.displaced T₃ ε X)
        ∂Conditioned.product volume r := by
  have z := signed_integral T₃ J₀.a j a e h.a
  rw [marked_signed j a e b x h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  rw [TiltProduct.law,← z,← mul_assoc,mul_div_cancel₀ _ nz]

#print axioms gauge_admitted
#print axioms marked_signed
#print axioms normalized_signed

end YMCS.Marked.XJ.Match.Compatible
