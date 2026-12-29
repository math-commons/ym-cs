import CloverShellEarly
/-! Compute every mixed reflected entry exactly as a signed expectation of the original centered array. -/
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

theorem crossed_array (a : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (q : Fin m → Label) (y : Fin m → Site N) :
    crossed a (beta 1 a) k p x q y = signs q * expectation (beta 1 a) k
      (array a k (Fin.append p q) (Fin.append x (reflectSite ∘ y))
        (Fin.append x (reflectSite ∘ y))) := by
  rw [crossed,← avg_left]
  refine congrArg (expectation _ _) (funext fun U => ?_)
  rw [mul_left_comm]
  simp only [array,word,localQ,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

def squareCost (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) :=
  (a^(3*n))^2 * (crossed a β k p x p x).re

theorem square_le (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides) :
    squareCost o.a (beta 1 o.a) k p x ≤
    finiteMoment k o (Fin.append p p) (Fin.append x (reflectSite ∘ x)) := by
  rw [squareCost,crossed_array]
  have t := mul_le_mul_of_nonneg_left
    (Complex.re_le_norm (signs p * expectation (beta 1 o.a) k
      (array o.a k (Fin.append p p) (Fin.append x (reflectSite ∘ x)) (Fin.append x (reflectSite ∘ x)))))
    (sq_nonneg (o.a^(3*n)))
  rw [norm_mul,sign_norm,one_mul] at t
  refine t.trans ?_
  rw [finiteMoment,Nat.mul_add,pow_add,← sq]
  exact mul_le_mul_of_nonneg_left (norm_expect _ _ _) (sq_nonneg _)

end YMCS.Marked.Shell
end
