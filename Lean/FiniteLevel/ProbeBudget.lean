import EarlierTimes
/-!
# Passing the tolerance from one crossing to the next
All three probe parameters can be chosen polynomially in the rank ceiling.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {d p q n : ℕ} {a b : ℝ}

lemma early_price (v : 1 ≤ b) (h : 16 ≤ n) (g : a ≤ 1/(n:ℝ)^3) :
    a ≤ 1/16 ∧ earlyCost a (b^3) n ≤ 32*b^3/n := by
  have l : (16:ℝ) ≤ n := by exact_mod_cast h
  have m : 1 ≤ (n:ℝ) := by linarith only [l]
  have z : (0:ℝ) < n := zero_lt_one.trans_le m
  have w := pow_le_pow_right₀ m (by decide : 1 ≤ 3)
  rw [pow_one] at w
  have e := g.trans (one_div_le_one_div_of_le z w)
  have u : (n:ℝ)^2*a ≤ 1/n := by
    refine (mul_le_mul_of_nonneg_left g (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp)
  have o : 1/n ≤ b^3/n := div_le_div_of_nonneg_right (one_le_pow₀ v) z.le
  refine ⟨e.trans (one_div_le_one_div_of_le (by norm_num) l),?_⟩
  unfold earlyCost
  rw [mul_div_assoc,show 1/(n:ℝ)*b^3 = b^3/n by ring]
  linarith only [o,e,u,one_div_pos.mpr z]

structure Dials (d : ℕ) (b : ℝ) (p q n : ℕ) : Prop where
  first : Scale d b p
  second : Scale d b q
  enough : 16 ≤ n
  precision : price b p ≤ 1/(n:ℝ)^3
  time : 32*b^3/n ≤ allowance q

lemma Dials.restore (u : Dials d b p q n) {Z w : ℕ → ℝ}
    (h : Padded Z w) (z : ThreeNear (fun t => Z (4*t)) d (price b p)) (v : Z 1 ≤ b^3) :
    ThreeNear (fun t => Z (2*t)) d (allowance q) := by
  obtain ⟨a,c⟩ := early_price u.first.one u.enough u.precision
  have r := early h z a (by have := u.enough; omega : 0 < n) v
  have g := c.trans u.time
  exact ⟨r.1.trans g,r.2.1.trans g,r.2.2.trans g⟩

lemma enough_origin (u : Scale d b p) {Z w : ℕ → ℝ} (h : Padded Z w)
    (v : ThreeNear Z d (allowance p / 512)) :
    ThreeNear (fun t => Z (2*t)) d (allowance p) := by
  have z := u.unit
  have g := u.positive
  have r (k : ℕ) (a : 1 ≤ k) (c : k ≤ 3) :
      |Z (2*k)-d| ≤ allowance p := by
    have m : ((2*k:ℕ):ℝ) ≤ 6 := by exact_mod_cast (show 2*k ≤ 6 by omega)
    have o := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) m 2) g.le
    exact (line_control h v (by omega : 0 < 2*k)
      (by linarith only [z,o,g])).trans (by linarith only [o,g])
  exact ⟨r 1 (by decide) (by decide),r 2 (by decide) (by decide),r 3 (by decide) (by decide)⟩

end SingleCut

#print axioms SingleCut.early_price
#print axioms SingleCut.Dials.restore
#print axioms SingleCut.enough_origin

end FiveBox
end YMCS.Marked.FiniteLevel
