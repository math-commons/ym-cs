import LoopTimeTileArea
/-!
# Quadratic tests in the side length of a signed rectangle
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


variable (c : Cut N) (d : EvenBox N) (b : 1 ≤ β)
variable (p : j ≠ c.axis) (l s : ℕ)
include d b p

theorem test (r : ℝ) {u v : ℕ} (h : u ≤ c.width) (k : v ≤ c.width) :
    let f := Tile.row β l c.axis j s N
    2*r*f (u+v) ≤ r^2*f (2*u)+f (2*v) := by
  obtain ⟨A,a,g⟩ := Tile.hankel c d b p l s ![u,v] (by intro x; fin_cases x <;> simp [h,k])
  have w := InfiniteBox.two_scalars _ a r 1
  simp only [g,Matrix.cons_val_zero,Matrix.cons_val_one,add_comm v u] at w
  dsimp only
  rw [two_mul u,two_mul v]
  linarith only [w]

theorem lower (n : ℕ) (h : n ≤ c.width) :
    let f := Tile.row β l c.axis j s N
    f 1 ^ (2*n) ≤ f (2*n) := by
  let f := Tile.row β l c.axis j s N
  have u : f 0 = 1 := Tile.zero d b l s _ _
  have z : (f 1)^2 ≤ f 2 := by
    have t := test c d b p l s (f 1) (u:=0) (v:=1) (by omega)
      (by have := c.two; omega)
    change 2*f 1*f (0+1) ≤ f 1 ^2*f (2*0)+f (2*1) at t
    rw [mul_zero,u] at t
    linarith
  have y (r : ℕ) (a : r+1 ≤ c.width) : f 1^2*f (2*r) ≤ f (2*(r+1)) := by
    induction r with
    | zero => simpa only [mul_zero,u,mul_one,zero_add] using
        (show f 1^2*f (2*0) ≤ f (2*(0+1)) by rw [mul_zero,u,mul_one]; exact z)
    | succ r ih =>
      have t := test c d b p l s (f 1^2) (u:=r) (v:=r+2) (by omega) a
      change 2*(f 1^2)*f (r+(r+2)) ≤ (f 1^2)^2*f (2*r)+f (2*(r+2)) at t
      rw [show r+(r+2)=2*(r+1) by omega] at t
      linarith only [t,mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg (f 1))]
  change f 1 ^ (2*n) ≤ f (2*n)
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,mul_comm]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg (f 1))).trans (y n h)

#print axioms test
#print axioms lower

end Reference
end YMCS.Torus.WilsonLoop.Time
