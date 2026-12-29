import CloverShellLayoutOffset
/-! Place all eight-site intervals inside a common partition of bounded width. -/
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

def width (n : ℕ) := 8*(n+1)

theorem fit_cells (x : Fin n → ℕ) : ∃ j ≤ 8*n, ∃ v u : Fin n → ℕ,
    ∀ d, x d+j = width n * v d + u d ∧ u d+8 ≤ width n := by
  obtain ⟨j,h,b⟩ := offset_index (fun d => x d / 8)
  refine ⟨8*j,by omega,fun d => (x d / 8+j)/(n+1),
    fun d => 8*((x d / 8+j)%(n+1))+x d%8,fun d => ?_⟩
  have q : (x d / 8+j) % (n+1) < n := b d
  have s := Nat.mod_add_div (x d / 8+j) (n+1)
  simp only [width]
  rw [Nat.mul_assoc]
  constructor <;> omega

end Unpaired

end YMCS.Marked.Shell
end
