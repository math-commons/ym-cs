import CloverShellCoarsePower
import CloverShellCoarseSpot
/-! Every fixed sublinear power of the inverse spacing yields a valid sparse grid in the one-point criterion and ordered centered products. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

theorem any_power {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (n : ℕ) :
    ∃ h, ∀ L, SparseScale L (powerStride θ) n (h+1) := by
  obtain ⟨h,w⟩ := exists_nat_gt ((n:ℝ)/(1-θ))
  rw [div_lt_iff₀ (sub_pos.mpr b)] at w
  refine ⟨h,fun L => power_scale L a b _ _ ?_⟩
  push_cast
  nlinarith

theorem fixed_power (k : ℤ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ SparseEstimate k.natAbs (powerStride θ) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ p : Fin r → Label, Settles (reducedWord k.natAbs p)) := by
  obtain ⟨h,v⟩ := any_power a b 3
  exact fixed_sparse k (j:=h) (fun L _ => v L) hg hR

variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

theorem power_spots {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (l : ℕ) (p : Fin n → Label) {z : ℂ}
    (e : ∀ᶠ q in approach thermalNode L, Margin S T q (x q) (y q))
    (u : ∀ W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L), W.size = S.size →
      (∀ q, powerStride θ q ∣ W.len q) → (∀ᶠ q in approach thermalNode L, Margin W T q (x q) (y q)) →
      Tendsto (fun q => localRead l p (spotGrid W A E q (x q) (y q))) (approach thermalNode L) (𝓝 z)) :
    Tendsto (fun q => localRead l p (spotGrid S A E q (x q) (y q))) (approach thermalNode L) (𝓝 z) := by
  obtain ⟨_,v⟩ := any_power a b (3*n)
  exact sparse_spots S T A E (v L) l p e u
end Unpaired

end YMCS.Marked.Shell
end
