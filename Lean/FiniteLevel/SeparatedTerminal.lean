import SeparatedProduct
/-!
# Replacing terminal packet fields by constants in a signed normalized reading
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



namespace Separated


variable {ε K : ℝ} {v : Fin n → ℂ}

lemma terminal_error (a : GridReceipt p γ ξ A₀ C ρ i F W₀ I J) (z : 0 < ρ)
    (room : PacketRoom p A₀ C R δ r q M F) (e : 0 ≤ ε)
    (b : Bounded g) {v : ℂ} (y : ∀ U, ‖g U - v‖ ≤ ε) :
    ‖I.normalizedProbe g - v‖ ≤ ε * (1 + exp (R + δ*F)) := by
  have r₀ := norm_pos_iff.mp a.weight.1
  have t : PricedField ε (fun U => g U - v) := ⟨b.meas.sub measurable_const,y⟩
  have h := t.terminal e a z
  rw [read_sub I b (bounded_scalar M v),read_const r₀] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (exp_le_exp.mpr (room.mass a.pos)) _) e)

lemma terminal_product (a : GridReceipt p γ ξ A₀ C ρ i F W₀ I J) (z : 0 < ρ)
    (room : PacketRoom p A₀ C R δ r q M F) (e : 0 ≤ ε) (k : 1 ≤ K)
    (b : ∀ j, Bounded (ψ j)) (c : ∀ j U, ‖ψ j U‖ ≤ K)
    (d : ∀ j, ‖v j‖ ≤ K) (y : ∀ j U, ‖ψ j U - v j‖ ≤ ε) :
    ‖raw I ψ univ - ∏ j, v j‖ ≤ modProd n K * (ε * (1 + exp (R + δ*F))) := by
  rw [← mul_assoc]
  exact terminal_error a z room (mul_nonneg (modProd_pos n k) e) (bounded_all b univ)
    (fun U => full_product (f:=fun i => ψ i U) k e (fun j => c j U) d (fun j => y j U))

lemma terminal_single (a : GridReceipt p γ ξ A₀ C ρ i F W₀ I J) (z : 0 < ρ)
    (room : PacketRoom p A₀ C R δ r q M F) (e : 0 ≤ ε)
    (b : ∀ j, Bounded (ψ j)) (y : ∀ j U, ‖ψ j U - v j‖ ≤ ε) (j : Fin n) :
    ‖raw I ψ {j} - v j‖ ≤ ε * (1 + exp (R + δ*F)) := by
  simpa only [raw,prod_singleton] using terminal_error a z room e (b j) (y j)

#print axioms terminal_error
#print axioms terminal_product
#print axioms terminal_single

end Separated
end YMCS.Marked.XJ.Match.Compatible
