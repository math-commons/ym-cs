import LoopTimeTileHankel
/-!
# A bound linear in one side length with the other side held fixed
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

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable (c : Cut N) (d : EvenBox N) (b : 1 ≤ β)
variable (p : j ≠ c.axis) (l s : ℕ)

lemma unit_row (i j : Axis) (s : ℕ) : row β l i j s N 1 = Bar.row β l j i N s := by
  rw [← start β l i j s (0:Site N),← Bar.evaluate j i (0:Site N) s]
  exact congrArg (fun F => (expectation β (l:ℤ) F).re) (funext fun U => flip _ _ _ U _ _)

include d b in
lemma zero (i j : Axis) :
    row β l i j s N 0 = 1 := by
  rw [← start β l i j s (0:Site N),← Bar.zero d b l i j,← Bar.evaluate i j (0:Site N) 0]
  refine congrArg (fun F => (expectation β (l:ℤ) F).re) (funext fun U => ?_)
  rw [← close,← close,arc_zero,arc_zero,mul_inv_cancel,mul_inv_cancel]

include d b p

lemma even (a : ℕ) (q : a+2 ≤ c.width) :
    let f := row β l c.axis j s N
    2 * f (2*(a+1)) ≤ f (2*a) + f (2*(a+2)) := by
  obtain ⟨A,h,k⟩ := hankel c d b p l s (fun i : Fin 2 => a+2*i.val) (by intro i;omega)
  have u := InfiniteBox.two_scalars _ h 1 1
  simp [k] at u
  dsimp only
  simp only [two_mul,add_assoc,add_left_comm,add_comm] at u ⊢
  linarith only [u]

lemma first (q : 1 ≤ c.width) :
    let f := row β l c.axis j s N
    2 * f 1 ≤ f 0 + f 2 := by
  obtain ⟨A,h,k⟩ := hankel c d b p l s (fun i : Fin 2 => i.val) (by intro i;omega)
  have u := InfiniteBox.two_scalars _ h 1 1
  simp [k] at u
  dsimp only
  linarith only [u]

lemma triangle (x y : ℕ) (a : x ≤ c.width) (g : y ≤ c.width) :
    let f := row β l c.axis j s N
    1 - f (x+y) ≤ 2 * (1 - f x + (1 - f y)) := by
  obtain ⟨A,h,k⟩ := hankel c d b p l s ![x,0,y] (by intro i;fin_cases i <;> simp [a,g])
  have t := three_point h 1
  simp [k,zero d b l s,add_comm y x] at t
  dsimp only
  linarith only [t,(abs_le.mp (short d β l c.axis j s (x+x))).2,
    (abs_le.mp (short d β l c.axis j s (y+y))).2]

lemma linear_even (n : ℕ) (u : n ≤ c.width) :
    let f := row β l c.axis j s N
    1 - f (2*n) ≤ 2*(n:ℝ) * (1 - f 1) :=
  Bar.even_growth (zero d b l s c.axis j) (first c d b p l s (by have := c.two;omega))
    (even c d b p l s) u

lemma linear_half (n : ℕ) (u : n ≤ c.width) :
    let f := row β l c.axis j s N
    1 - f n ≤ 2*n * (1 - f 1) := by
  have h := linear_even c d b p l s (n/2) (by omega)
  have t := (abs_le.mp (short d β l c.axis j s 1)).2
  dsimp only at h ⊢
  rcases show n = 2*(n/2) ∨ n = 1+2*(n/2) by omega with e|e
  · conv_lhs => rw [e]
    have a : (n:ℝ) = 2*((n/2:ℕ):ℝ) := by exact_mod_cast e
    rw [← a] at h
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr t)]
  conv_lhs => rw [e]
  have a : (n:ℝ) = 1 + 2*((n/2:ℕ):ℝ) := by exact_mod_cast e
  rw [a]
  linarith only [h,triangle c d b p l s 1 (2*(n/2)) (by have := c.two;omega) (by omega)]

theorem linear (n : ℕ) (u : n ≤ c.width + c.width) :
    let f := row β l c.axis j s N
    1 - f n ≤ 4*n * (1 - f 1) := by
  let x := n/2
  let y := n-x
  have v : n = x+y := by unfold y x;omega
  have a : x ≤ c.width := by unfold x;omega
  have g : y ≤ c.width := by unfold y x;omega
  dsimp only
  rw [v,Nat.cast_add]
  linarith only [triangle c d b p l s x y a g,linear_half c d b p l s x a,linear_half c d b p l s y g]


end Tile

#print axioms Tile.unit_row
#print axioms Tile.zero
#print axioms Tile.even
#print axioms Tile.first
#print axioms Tile.triangle
#print axioms Tile.linear_even
#print axioms Tile.linear_half
#print axioms Tile.linear

end YMCS.Torus.WilsonLoop.Time
