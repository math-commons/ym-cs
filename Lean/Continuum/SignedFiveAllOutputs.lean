import SignedFiveReadParts
/-! Signed exclusion of the complete first output union, with complex local products. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

variable {A : Fin n → Field (Cells.fine o M) → ℂ} {z₀ : Fin n → Site (Cells.fine o M)}

def AllOutputs (k : ℤ) (o : ℕ+) (τ : ℝ) (q : Mesh 1) (M : Shape) (n j : ℕ) :=
  ∀ (Y : Site M → Comparison.Test M), (∀ x, Facial x (Y x)) →
    (∀ x, Forces x (cutLevel o q) (Y x)) → ∀ S : Finset (Site M),
    ∀ (A : Fin n → Field (Cells.fine o M) → ℂ) (z : Fin n → Site (Cells.fine o M)),
      (∀ i, Box (spanFine o) (shiftedTo (z i) (A i))) →
      ‖outgoing (beta 1 q.a) k (cooling o q/τ) (pass Y S).rest (productAt A)‖ ≤ q.a^(j+1)

theorem all_outputs (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      AllOutputs k o τ q M n j := by
  filter_upwards [all_noise k h o p n (j+1),spare_power L (4^n) j]
    with q u b M e Y y g S A z h₀
  have r : 0 < cooling o q := div_pos (beta_pos q) (by positivity)
  rw [productAt_eq A z,outgoing_parts _ h₀ _ _ _ (div_pos r p).le]
  refine (norm_sum_le _ _).trans (le_trans ?_ b)
  rw [← blend_norm,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul,together_value]
  exact mul_le_mul_of_nonneg_left
    (u M e Y y g S _ _ (anchorSet_le _) (fun i _ =>
      together_local (fun r => mask_local (h₀ r) (a r) 2) i)) (norm_nonneg _)

end YMCS.Marked.Shell.LocalPhase
end
