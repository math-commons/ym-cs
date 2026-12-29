import CloverShellCoarseMean
/-! Cyclic interpolation in all three variable rectangular periods. -/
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
variable {M J R : Mesh 1 → ℕ} {h l : ℕ} {z : ℂ}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem regular_compare (v₀ : SparseScale L M 3 (h+1)) (Y : Mesh 1 → ℂ) (l : ℕ)
    (v : ∀ i j k : ℕ, Tendsto
      (armResponse (regularArm S v₀ i) (regularArm A v₀ j) (regularArm E v₀ k) l (diag 0) - Y)
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l (diag 0) - Y) (approach thermalNode L) (𝓝 z) := by
  apply regular_diff S A E v₀ Y l (diag 0)
  intro i
  rw [show (0:Axis) = cyc 2 by decide,response_cycle]
  apply regular_diff A E (regularArm S v₀ i) v₀ Y l (diag 2)
  intro j
  rw [show (2:Axis) = cyc 1 by decide,response_cycle]
  apply regular_diff E (regularArm S v₀ i) (regularArm A v₀ j) v₀ Y l (diag 1)
  intro k
  rw [show (1:Axis) = cyc 0 by decide,response_cycle]
  exact v i j k
end Unpaired

end YMCS.Marked.Shell
end
