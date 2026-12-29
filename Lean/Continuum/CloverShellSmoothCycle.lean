import CloverShellSmoothDouble
import CloverShellLayoutLipschitz
/-! Recover the joint torus limit from shifts on all three axes with the same subtraction. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

lemma response_cycle (k : ℤ) (j : Axis) :
    armResponse S A E k (diag (cyc j)) = armResponse A E S k (diag j) := by
  funext q
  change (armMean S A E k (diag (cyc j)) q - center (beta 1 q.a) k q.ref (diag (cyc j))) /
    (q.a:ℂ)^3 = (armMean A E S k (diag j) q - center (beta 1 q.a) k q.ref (diag j)) / (q.a:ℂ)^3
  rw [arm_cycle,← center_cycle]

theorem restore_three (l m : ℕ) {z : ℂ}
    (v : ∀ i j k : ℕ, Tendsto
      (armResponse (liftArm S m i) (liftArm A m j) (liftArm E m k) l (diag 0))
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l (diag 0)) (approach thermalNode L) (𝓝 z) := by
  apply restore_arm S A E l (diag 0) (offset_small S m)
  intro i
  rw [show (0:Axis) = cyc 2 by decide,response_cycle]
  apply restore_arm A E (liftArm S m i) l (diag 2) (offset_small A m)
  intro j
  rw [show (2:Axis) = cyc 1 by decide,response_cycle]
  apply restore_arm E (liftArm S m i) (liftArm A m j) l (diag 1) (offset_small E m)
  intro k
  rw [show (1:Axis) = cyc 0 by decide,response_cycle]
  exact v i j k
end Unpaired

end YMCS.Marked.Shell
end
