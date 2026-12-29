import CloverShellEndpoint
import CloverShellJoin
/-! A combined estimate with only three endpoint squares. Their normalization includes the lattice volume carried by each marking. -/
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

def scaledStep (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (q : Fin m → Label) (y : Fin m → Site N) (u : ℤ) :=
  a^(3*(n+m)) * ‖changeTime a β k p x q y u‖

theorem temporal (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (q : Fin m → Label) (j : ℕ) (h : roomFor r x u (2^j))
    (z : insideCut r y) :
    (4:ℝ)^j * (scaledStep a β k p x q y u)^2 ≤
      (squareCost a β k p (later x (u-2^j)) +
       squareCost a β k p (later x (u+2^j))) * squareCost a β k q y := by
  have b : (0:ℤ) ≤ 2^j := by positivity
  have t := height_nn (x:=x) (u:=u) e a g k p (h _ (by omega) (by omega))
  have d := change_bound e a g k p q j h z
  have c : rise (height a β k p x) u (2^j) ≤
      height a β k p x (u-2^j) + height a β k p x (u+2^j) := by
    unfold rise
    linarith only [t]
  have w := mul_le_mul_of_nonneg_left
    (d.trans (mul_le_mul_of_nonneg_right c (crossed_nn e a g k q z)))
    (sq_nonneg (a^(3*(n+m))))
  simp only [height,Nat.mul_add,pow_add,mul_pow] at w
  simp only [scaledStep,squareCost,Nat.mul_add,pow_add,mul_pow]
  linarith only [w]

end YMCS.Marked.Shell
end
