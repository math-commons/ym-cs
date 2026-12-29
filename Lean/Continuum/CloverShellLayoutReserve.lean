import CloverShellLayoutCut
/-! Finitely many marked points leave a common reserve of positive physical size in each coordinate. -/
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

theorem plenty (h : L ∈ sizes) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ t : Axis,
      (n+1)*reserve n (blocks δ o) ≤ (o.sides t).val := by
  let A := 8*n+width n+3
  obtain ⟨δ,p,v⟩ := fits_arm h ((n+1)*A)
  refine ⟨δ,p,?_⟩
  filter_upwards [v] with o b t
  refine le_trans ?_ (b t)
  have u := blocks_pos δ o
  have q : reserve n (blocks δ o) ≤ A * blocks δ o := by
    unfold reserve A
    nlinarith [Nat.mul_le_mul_left (8*n+width n+1) u]
  refine (Nat.mul_le_mul_left _ q).trans ?_
  unfold span
  nlinarith [Nat.zero_le ((n+1)*A*blocks δ o)]

end Unpaired

end YMCS.Marked.Shell
end
