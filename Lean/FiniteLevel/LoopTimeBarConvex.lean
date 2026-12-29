import LoopTimeBarHankel
/-!
# Convexity of the even Wilson rows and of their adjacent-difference Gram norms
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

variable (c : Cut N) (d : EvenBox N) (b : 1 ≤ β)
variable (p : j ≠ c.axis) (l : ℕ)

def drop (f : ℕ → ℝ) (a : ℕ) := f (2*a) - 2*f (2*a+1) + f (2*(a+1))

include d b p

lemma even (a : ℕ) (q : a+2 ≤ c.width) :
    let f := row β l c.axis j N
    2 * f (2*(a+1)) ≤ f (2*a) + f (2*(a+2)) := by
  obtain ⟨A,h,k⟩ := hankel c d b p l (fun i : Fin 2 => a+2*i.val) (by intro i;omega)
  have u := InfiniteBox.two_scalars _ h 1 1
  simp [k] at u
  dsimp only
  simp only [two_mul,add_assoc,add_left_comm,add_comm] at u ⊢
  linarith only [u]

lemma first (q : 1 ≤ c.width) :
    let f := row β l c.axis j N
    2 * f 1 ≤ f 0 + f 2 := by
  obtain ⟨A,h,k⟩ := hankel c d b p l (fun i : Fin 2 => i.val) (by intro i;omega)
  have u := InfiniteBox.two_scalars _ h 1 1
  simp [k] at u
  dsimp only
  linarith only [u]

lemma adjacent (a : ℕ) (q : a+3 ≤ c.width) :
    let f := drop (row β l c.axis j N)
    2 * f (a+1) ≤ f a + f (a+2) := by
  obtain ⟨A,h,k⟩ := hankel c d b p l (fun i : Fin 2 × Fin 2 => a+2*i.1.val+i.2.val)
    (by intro i;omega)
  have z := InfiniteBox.compress_form _ h ![1,-1]
  have u := InfiniteBox.two_scalars _ z 1 1
  simp [Fin.sum_univ_two,k] at u
  dsimp only [drop]
  ring_nf at u ⊢
  linarith only [u]

end Bar

#print axioms Bar.even
#print axioms Bar.first
#print axioms Bar.adjacent

end YMCS.Torus.WilsonLoop.Time
