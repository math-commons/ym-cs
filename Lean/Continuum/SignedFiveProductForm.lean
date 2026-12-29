import SignedFiveFiveSeparation
/-! A test involving only products of absolute values after the signed integrations. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
def products (Z : Five.Box) (u v : ℝ) :=
  Z 1 1 1 * Z 1 1 3 ^ 3 * Z 1 3 3 ^ 3 * Z 3 3 3 ≤ Real.exp (8*u) * Z 2 2 2 ^ 8 ∧
  Z 1 1 1 ^ 3 ≤ v^2 * Z 1 1 3

lemma products_iff (F : Five.Box) (h : 0 ≤ v) :
    products (fun t x y => Real.exp (F t x y)) u v ↔
    Five.delta F ≤ u ∧ Real.exp (Five.logB F) ≤ v := by
  unfold products
  apply and_congr
  · simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Five.delta]
    push_cast
    constructor <;> intro e <;> linarith
  have e : Real.exp (F 1 1 1) ^ 3 =
      Real.exp (Five.logB F) ^ 2 * Real.exp (F 1 1 3) := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold Five.logB
    push_cast
    ring
  rw [e,mul_le_mul_iff_left₀ (Real.exp_pos _)]
  exact sq_le_sq₀ (Real.exp_pos _).le h

end YMCS.Marked.Shell.LocalPhase
end
