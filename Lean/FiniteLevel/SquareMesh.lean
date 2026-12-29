import SitePowers
/-!
# Sampling and enlarging without changing the lattice spacing
The three thermal readings have spatial sides four.
The concluding fit uses a new length unit of four times the original.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open SingleCut
namespace Schedule
variable (B : Schedule) (l j : ℕ) (a : ℝ) {t x y : ℕ}

def four : Schedule :=
  ⟨4*B.R,4*B.H,B.ell,mul_pos (by norm_num) B.pos,by have := B.many; omega,B.grows⟩

lemma count_four : B.four.count j = B.count j*4 := by
  unfold count four
  dsimp only
  ring

lemma spacing_four : B.four.spacing j = B.spacing j := by
  rw [spacing,spacing,count_four]
  change 4*B.R/↑(B.count j*4) = _
  push_cast
  ring

def signedGrid :=
  site (beta 1 (B.spacing j)) l (a/(B.count j:ℝ)^3)

theorem block : Block (B.signedGrid l j a) (B.count j) := by
  have g := B.spacing_pos j
  exact site_block (by unfold beta; positivity) _ _ (B.count_two j)

lemma sample_grid (p : 0 < t) (q : 0 < x) (r : 0 < y) :
    B.signedGrid l j a (B.count j*t) (B.count j*x) (B.count j*y) =
      exp (B.logs l j (t,x,y)-a*vol (t,x,y)) := by
  rw [B.log_eq l j p,panelLog,B.side_exact _ q,B.side_exact _ r,signedGrid,site]
  rw [Nat.mul_comm (B.count j) t,Nat.mul_comm (B.count j) x,Nat.mul_comm (B.count j) y]
  congr 2
  simp only [vol,Nat.cast_mul]
  have h : (0:ℝ) < B.count j := Nat.cast_pos.mpr (B.count_pos j)
  field_simp

lemma sample_four (p : 0 < t) (q : 0 < x) (r : 0 < y) :
    B.signedGrid l j a (B.count j*(4*t)) (B.count j*(4*x)) (B.count j*(4*y)) =
      exp (B.four.logs l j (t,x,y)-(a*64)*vol (t,x,y)) := by
  rw [B.sample_grid l j a (by positivity) (by positivity) (by positivity),
    B.log_eq l j (by positivity),B.four.log_eq l j p,panelLog,panelLog,
    B.side_exact _ (by positivity),B.side_exact _ (by positivity),B.four.side_exact _ q,
    B.four.side_exact _ r,B.spacing_four,B.count_four]
  have d (n : ℕ) : 4*n*B.count j = n*(B.count j*4) := by ring
  rw [d,d,d]
  congr 2
  simp only [vol,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Schedule

#print axioms Schedule.count_four
#print axioms Schedule.spacing_four
#print axioms Schedule.block
#print axioms Schedule.sample_grid
#print axioms Schedule.sample_four

end FiveBox
end YMCS.Marked.FiniteLevel
