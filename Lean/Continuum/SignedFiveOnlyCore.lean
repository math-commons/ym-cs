import SignedFiveCoarseExterior
/-! The accepted-output part of the rejected window is the sole remaining term for any window. -/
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

def coreRemainder (D : Window o M) (τ : ℝ) (k : ℤ) (q : Mesh 1)
    (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)) :=
  inCore D τ (cooling o q) (pushedWord k q d a z) / Z (Cells.fine o M) (beta 1 q.a) k

lemma left_over (D : Window o M) (τ : ℝ) (k : ℤ) (q : Mesh 1) (b : 0 ≤ cooling o q/τ)
    (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)) :
    discarded D τ k q b d a z - coreRemainder D τ k q d a z =
      outgoing (beta 1 q.a) k (cooling o q/τ) (Forest.exterior M (cutLevel o q))
        (physicalWord q d a z) := by
  rw [discarded,repartition D b (pushed_int k q d a z),add_div,coreRemainder,add_sub_cancel_right]
  rfl

theorem only_core (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)),
      NaturalChoice k q d a z → ∀ (D : Window o M) (b : 0 ≤ cooling o q/τ),
        ‖discarded D τ k q b d a z - coreRemainder D τ k q d a z‖ ≤ q.a^(j+1) := by
  filter_upwards [coarse_actual k h o p n j] with q r M e d a z v D b
  rw [left_over]
  exact r M e d a z v

end YMCS.Marked.Shell.LocalPhase
end
