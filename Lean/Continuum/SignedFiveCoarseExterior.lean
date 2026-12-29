import SignedFivePhysicalUnion
/-! Global first-output rejection for the actual physical subtraction conventions. -/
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

theorem coarse_exterior (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)),
      (∀ i, ‖d i‖ ≤ beta 1 q.a) →
      ‖outgoing (beta 1 q.a) k (cooling o q/τ) (Forest.exterior M (cutLevel o q))
        (physicalWord q d a z)‖ ≤ q.a^(j+1) := by
  filter_upwards [all_outputs k h o p n (j+1+4*n),wide_eventually h,spare_power L (8^n) j]
    with q b w y M e d a z v
  rw [e] at w
  exact ((b M e).outside w d a z v).trans y

theorem coarse_actual (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)),
      NaturalChoice k q d a z →
      ‖outgoing (beta 1 q.a) k (cooling o q/τ) (Forest.exterior M (cutLevel o q))
        (physicalWord q d a z)‖ ≤ q.a^(j+1) := by
  filter_upwards [coarse_exterior k h o p n j,centers_fit k h n] with q b s M e d a z v
  exact b M e d a z (s _ e _ _ _ v)

end YMCS.Marked.Shell.LocalPhase
end
