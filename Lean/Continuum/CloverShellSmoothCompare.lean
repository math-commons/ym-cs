import CloverShellSmoothStrideSpots
/-! Recover any rectangular arm in a difference, even when the other endpoint has no known limit. -/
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

theorem stride_diff (M : Mesh 1 → ℂ) (l b : ℕ) (a : 0 < m) (p : Label) {z : ℂ}
    (v : ∀ j, Tendsto (armResponse (residueArm S m b j) A E l p - M)
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l p - M) (approach thermalNode L) (𝓝 z) := by
  let H := fun (q : Mesh 1) j => responseAt l q (A.len q) (E.len q) p
      (S.len q+j*residueStep S m b q) - M q
  have e : Flat (approach thermalNode L) 4 H := by
    intro j
    simp only [H,variation_sub 1 4 j _ (fun _ => M _),variation_const,sub_zero,progression]
    exact fourth_limit (advanceArm S (residue_small S m b).1 j) A E l p (residue_small S m b)
  have y := stride_recovery e a 1 (z:=z) v 0
  simp only [H,zero_mul,add_zero] at y
  exact y

theorem stride_compare (M : Mesh 1 → ℂ) (l m : ℕ) (b : Axis → ℕ) (a : 0 < m) {z : ℂ}
    (v : ∀ i j k : ℕ, Tendsto
      (armResponse (residueArm S m (b 2) i) (residueArm A m (b 0) j) (residueArm E m (b 1) k) l (diag 0) - M)
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l (diag 0) - M) (approach thermalNode L) (𝓝 z) := by
  apply stride_diff S A E M l (b 2) a (diag 0)
  intro i
  rw [show (0:Axis) = cyc 2 by decide,response_cycle]
  apply stride_diff A E (residueArm S m (b 2) i) M l (b 0) a (diag 2)
  intro j
  rw [show (2:Axis) = cyc 1 by decide,response_cycle]
  apply stride_diff E (residueArm S m (b 2) i) (residueArm A m (b 0) j) M l (b 1) a (diag 1)
  intro k
  rw [show (1:Axis) = cyc 0 by decide,response_cycle]
  exact v i j k
end Unpaired

end YMCS.Marked.Shell
end
