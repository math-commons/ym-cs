import CloverShellSmoothResidue
/-! Single-length recovery by fourth differences for any fixed congruence class. -/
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

theorem stride_arm (l b : ℕ) (a : 0 < m) (p : Label) {z : ℂ}
    (v : ∀ j, Tendsto (armResponse (residueArm S m b j) A E l p)
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l p) (approach thermalNode L) (𝓝 z) := by
  let H := fun (q : Mesh 1) j => responseAt l q (A.len q) (E.len q) p
      (S.len q+j*residueStep S m b q)
  have e : Flat (approach thermalNode L) 4 H := by
    intro j
    simp only [H,progression]
    exact fourth_limit (advanceArm S (residue_small S m b).1 j) A E l p (residue_small S m b)
  have y := stride_recovery e a 1 (z:=z) v 0
  simp only [H,zero_mul,add_zero] at y
  exact y
end Unpaired

end YMCS.Marked.Shell
end
