import CloverShellStepSize
/-! A mesh-independent squared difference estimate when the absolute local array moments are bounded. -/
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

def momentCap (k : ℤ) (o : Mesh 1) (n : ℕ) (A : ℝ) :=
  ∀ (p : Fin (n+n) → Label) (x : Fin (n+n) → Site o.sides), finiteMoment k o p x ≤ A

def stepCap (k : ℤ) (o : Mesh 1) (n m : ℕ) (C : ℝ) :=
  ∀ r : ℕ, (o.sides 2).val = r+1+r+1 →
  ∀ (p : Fin n → Label) (x : Fin n → Site o.sides)
    (q : Fin m → Label) (y : Fin m → Site o.sides) (u : ℤ) (j : ℕ),
    roomFor r x u (2^j) → insideCut r y →
      (4:ℝ)^j * (scaledStep o.a (beta 1 o.a) k p x q y u)^2 ≤ C

theorem from_caps {o : Mesh 1} (v : momentCap k o n A) (w : momentCap k o m B) :
    stepCap k o n m (2*A*B) := by
  intro r e p x q y u j h z
  have g := (beta_pos o).le
  have d := temporal e o.a g k p q j h z
  let T := squareCost (N:=o.sides) o.a (beta 1 o.a) k p
  let t := squareCost o.a (beta 1 o.a) k q y
  have l (x : Fin n → Site o.sides) : T x ≤ A := (square_le k o p x).trans (v _ _)
  have b : 0 ≤ t := mul_nonneg (sq_nonneg _) (crossed_nn e o.a g k q z)
  have c : t ≤ B := (square_le k o q y).trans (w _ _)
  have y₀ : 0 ≤ (2:ℤ)^j := by positivity
  have s := h u (by omega) (by omega)
  have hA : 0 ≤ A := (show 0 ≤ T (later x u) from mul_nonneg (sq_nonneg _) (crossed_nn e o.a g k p s)).trans (l _)
  rw [two_mul]
  exact d.trans (mul_le_mul (add_le_add (l _) (l _)) c b (add_nonneg hA hA))

end YMCS.Marked.Shell
end
