import SignedFiveVanishingOuter
/-! Uniform superpolynomial rejection estimate for the original first core window. -/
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

open Torus.Vacuum.Slice
variable {B : ℝ}

theorem core_discard (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)),
      (∀ i, ‖d i‖ ≤ beta 1 q.a) → ∀ b : 0 ≤ cooling o q/τ,
      ‖discarded (Forest.coreWindow o M (cooling o q)) τ k q b d a z‖ ≤ q.a^(j+1) := by
  filter_upwards [joint_complex k h o p n (j+1+4*n),wide_eventually h,spare_power L (8^n) j]
    with q r w y M e d a z v b
  rw [e] at w
  rw [core_loss]
  exact ((r M e).physical w d a z v b).trans y

theorem core_actual (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)),
      NaturalChoice k q d a z → ∀ b : 0 ≤ cooling o q/τ,
      ‖discarded (Forest.coreWindow o M (cooling o q)) τ k q b d a z‖ ≤ q.a^(j+1) := by
  filter_upwards [core_discard k h o p n j,centers_fit k h n] with q r s M e d a z v b
  exact r M e d a z (s _ e _ _ _ v) b

end YMCS.Marked.Shell.LocalPhase
end
