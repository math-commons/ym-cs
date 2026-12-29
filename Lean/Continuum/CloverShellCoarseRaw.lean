import CloverShellCoarseReserve
import CloverShellCriterion
/-! Uniform bound on every unaligned mesh after a simultaneous choice of free cuts. -/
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

def boxSignal (q : Mesh 1) (l : ℕ) (v w : Fin n → Index) (p : Fin n → Label) :=
  boxProducts l q (q.sides 0).val (q.sides 1).val v w p

theorem signal_high (a : L ∈ sizes) (u : 0 < δ) (l h : ℕ) (z : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ v w : Fin n → Index, RoomAt (2*blocks δ q) q v w → ∀ p : Fin n → Label,
        ‖variation 1 (boxSignal q l v w p) h (q.sides 2).val‖ ≤ C*q.a^h/q.a^(3*n) := by
  obtain ⟨C,c,t⟩ := boxes_high (physicalArm a 2) (commonArm 0 L u)
    (physicalArm a 0) (physicalArm a 1) l h z (fixed_jump L 1)
  refine ⟨C,c,?_⟩
  filter_upwards [t] with q y v w b p
  have j : BoxRoom (physicalArm a 2) (commonArm 0 L u) (physicalArm a 0) (physicalArm a 1) q v w := by
    unfold BoxRoom
    rw [zero_arm]
    exact b
  have b₀ := y v w j p
  rw [Nat.cast_one,mul_one] at b₀
  exact b₀
end Unpaired

end YMCS.Marked.Shell
end
