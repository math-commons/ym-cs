import LoopTimeBarGrowth
/-!
# A three-staple inequality removes the finite-period loss at odd lengths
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

include d b p

lemma triangle (x y : ℕ) (a : x ≤ c.width) (g : y ≤ c.width) :
    let f := row β l c.axis j N
    1 - f (x+y) ≤ 2 * (1 - f x + (1 - f y)) := by
  obtain ⟨A,h,k⟩ := hankel c d b p l ![x,0,y] (by intro i;fin_cases i <;> simp [a,g])
  have t := three_point h 1
  simp [k,zero d b,add_comm y x] at t
  dsimp only
  linarith only [t,(abs_le.mp (short d β l c.axis j (x+x))).2,
    (abs_le.mp (short d β l c.axis j (y+y))).2]

lemma linear_even (n : ℕ) (u : n ≤ c.width) :
    let f := row β l c.axis j N
    1 - f (2*n) ≤ 2*(n:ℝ) * (1 - f 1) :=
  even_growth (zero d b l c.axis j) (first c d b p l (by have := c.two;omega))
    (even c d b p l) u

lemma linear_half (n : ℕ) (u : n ≤ c.width) :
    let f := row β l c.axis j N
    1 - f n ≤ 2*n * (1 - f 1) := by
  have h := linear_even c d b p l (n/2) (by omega)
  have t := (abs_le.mp (short d β l c.axis j 1)).2
  dsimp only at h ⊢
  rcases show n = 2*(n/2) ∨ n = 1+2*(n/2) by omega with e|e
  · conv_lhs => rw [e]
    have a : (n:ℝ) = 2*((n/2:ℕ):ℝ) := by exact_mod_cast e
    rw [← a] at h
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr t)]
  conv_lhs => rw [e]
  have a : (n:ℝ) = 1 + 2*((n/2:ℕ):ℝ) := by exact_mod_cast e
  rw [a]
  linarith only [h,triangle c d b p l 1 (2*(n/2)) (by have := c.two;omega) (by omega)]

theorem linear (n : ℕ) (u : n ≤ c.width + c.width) :
    let f := row β l c.axis j N
    1 - f n ≤ 4*n * (1 - f 1) := by
  let x := n/2
  let y := n-x
  have v : n = x+y := by unfold y x;omega
  have a : x ≤ c.width := by unfold x;omega
  have g : y ≤ c.width := by unfold y x;omega
  dsimp only
  rw [v,Nat.cast_add]
  linarith only [triangle c d b p l x y a g,linear_half c d b p l x a,linear_half c d b p l y g]

end Bar

#print axioms Bar.triangle
#print axioms Bar.linear_even
#print axioms Bar.linear_half
#print axioms Bar.linear

end YMCS.Torus.WilsonLoop.Time
