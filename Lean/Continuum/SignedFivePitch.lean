import SignedFiveCounted
/-! Uniformly align arbitrary fixed-width patches at a fixed number of points. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}
variable {b : ℕ}

def gridSize (r n : ℕ) := (r+1)*(n+1)-1
def pitch (r : ℕ) := 8*(r+1)

lemma grid_ge (r n : ℕ) : n ≤ gridSize r n := by
  have y := Nat.le_mul_of_pos_left (n+1) (by omega : 0 < r+1)
  unfold gridSize
  omega

lemma grid_width (r n : ℕ) : Unpaired.width (gridSize r n) = pitch r * (n+1) := by
  unfold Unpaired.width gridSize pitch
  rw [Nat.sub_add_cancel (show 1 ≤ (r+1)*(n+1) from Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),mul_assoc]

lemma shift_bound (r n : ℕ) : pitch r * n ≤ 8 * gridSize r n := by
  have z := grid_width r n
  unfold Unpaired.width pitch at *
  rw [Nat.mul_add _ n 1,Nat.mul_one] at z
  omega

lemma fit_pitch (r : ℕ) (x : Fin n → ℕ) :
    ∃ j ≤ 8*gridSize r n, ∃ y u : Fin n → ℕ, ∀ d,
      x d+j = Unpaired.width (gridSize r n) * y d + u d ∧
        u d+(r+1) ≤ Unpaired.width (gridSize r n) := by
  let P := pitch r
  have v : 0 < P := by unfold P pitch; omega
  have h : r+1 ≤ P := by unfold P pitch; omega
  obtain ⟨j,b,t⟩ := offset_index (fun d => x d / P)
  refine ⟨P*j,(Nat.mul_le_mul_left P b).trans (shift_bound r n),
    fun d => (x d/P+j)/(n+1),fun d => P*((x d/P+j)%(n+1))+x d%P,fun d => ?_⟩
  have g := Nat.mod_add_div (x d/P+j) (n+1)
  have l := Nat.mod_add_div (x d) P
  have a := congrArg (P * ·) g
  rw [mul_add,mul_add P (x d/P)] at a
  rw [grid_width]
  change x d+P*j = P*(n+1)*((x d/P+j)/(n+1)) +
      (P*((x d/P+j)%(n+1))+x d%P) ∧
      (P*((x d/P+j)%(n+1))+x d%P)+(r+1) ≤ P*(n+1)
  constructor
  · rw [Nat.mul_assoc]
    omega
  have y := Nat.mul_le_mul_left P (show (x d/P+j)%(n+1)+1 ≤ n from t d)
  rw [Nat.mul_add,Nat.mul_one] at y
  rw [Nat.mul_add P n 1,Nat.mul_one]
  have := Nat.mod_lt (x d) v
  omega

end YMCS.Marked.Shell.LocalPhase
end
