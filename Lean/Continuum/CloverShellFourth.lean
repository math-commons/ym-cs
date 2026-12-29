import CloverShellEarly
/-! The positive second-difference test compares two temporal increments at the same midpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical ComplexOrder
open Half Reversal LinkRP
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {u v w : ℤ}
variable {F G H : Field N → ℂ}
variable {p : Fin n → Label} {x : Fin n → Site N}
variable {m : ℕ} {q : Fin m → Label} {y : Fin m → Site N}
variable {A B C : ℝ}

def roomFor (r : ℕ) (x : Fin n → Site N) (u d : ℤ) :=
  ∀ t : ℤ, u-d ≤ t → t ≤ u+d → insideCut r (later x t)

lemma roomFor.weaken {s : ℤ} (h : roomFor r x u v) (t : s ≤ v) : roomFor r x u s :=
  fun i b c => h i (by omega) (by omega)

theorem fourfold (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (b : 0 ≤ v) (h : roomFor r x u (2*v)) :
    4 * rise (height a β k p x) u v ≤ rise (height a β k p x) u (2*v) := by
  let t : Fin 3 → ℤ := fun i => u + (2*i.val - 2 : ℤ)*v
  have z : ∀ i : Fin 3, insideCut r (later x (t i)) := by
    intro i
    fin_cases i <;> apply h <;> norm_num [t] <;> omega
  apply rise_double (positive_times e a g k p x t z)
  intro i j
  apply middle
  unfold t
  ring

theorem doubling (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (m : ℕ) (h : roomFor r x u (2^m)) :
    (4:ℝ)^m * rise (height a β k p x) u 1 ≤ rise (height a β k p x) u (2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (2:ℤ)] at h ⊢
    have w := ih (h.weaken (show (2:ℤ)^m ≤ 2*2^m by
      linarith only [show (0:ℤ) ≤ 2^m by positivity]))
    rw [pow_succ' (4:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left w (by norm_num)).trans
      (fourfold e a g k p (by positivity) h)

end YMCS.Marked.Shell
end
