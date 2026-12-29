import CloverShellIncrement
/-! Cancellation of every constant contribution to the two moving factors, before any absolute-value bound. -/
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

lemma crossed_nn (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (h : insideCut r x) :
    0 ≤ (crossed a β k p x p x).re := by
  have v : later x 0 = x := by funext i; simp [later,clock_zero]
  simpa only [height,v] using height_nn (u:=0) (x:=x) e a g k p (by rwa [v])

def changeTime (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (q : Fin m → Label) (y : Fin m → Site N) (u : ℤ) :=
  crossed a β k p (later x (u-1)) q y - crossed a β k p (later x (u+1)) q y

theorem change_bound (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (q : Fin m → Label) (j : ℕ) (h : roomFor r x u (2^j))
    (z : insideCut r y) :
    (4:ℝ)^j * ‖changeTime a β k p x q y u‖^2 ≤
      rise (height a β k p x) u (2^j) * (crossed a β k q y q y).re := by
  have b : (1:ℤ) ≤ 2^j := one_le_pow₀ (by decide)
  have t := step_bound (u:=u) (v:=1) e a g k p q
    (h _ (by omega) (by omega)) (h _ (by omega) (by omega)) z
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (4:ℝ)^j)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (doubling e a g k p j h) (crossed_nn e a g k q z)

end YMCS.Marked.Shell
end
