import CloverShellInitial
import LocalGram
/-! A fourfold improvement at each doubling for the squared increment of a reflection-positive sequence. -/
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

def rise (f : ℤ → ℝ) (i d : ℤ) := f (i-d) - 2*f i + f (i+d)

lemma fourth {D : Fin 3 → Fin 3 → ℂ} (h : formPositive D) :
    0 ≤ (D 0 0).re - 2*(D 0 1).re + (D 0 2).re - 2*(D 1 0).re +
      4*(D 1 1).re - 2*(D 1 2).re + (D 2 0).re - 2*(D 2 1).re + (D 2 2).re := by
  have t := (Complex.nonneg_iff.mp (h ![1,-2,1])).1
  simp [Fin.sum_univ_succ,Complex.mul_re] at t
  linarith only [t]

lemma rise_double {D : Fin 3 → Fin 3 → ℂ} {f : ℤ → ℝ} (h : formPositive D)
    (z : ∀ i j : Fin 3, (D i j).re = f (u + ((i.val:ℤ) + (j.val:ℤ) - 2)*v)) :
    4 * rise f u v ≤ rise f u (2*v) := by
  have t := fourth h
  simp only [z] at t
  norm_num at t
  simp only [show u + -(2*v) = u - 2*v by ring,show u + -v = u - v by ring] at t
  unfold rise
  linarith only [t]

end YMCS.Marked.Shell
end
