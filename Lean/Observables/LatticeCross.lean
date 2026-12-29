import LatticeCooling

/-!
# Transport normalized log errors across spatial axes without dividing integer counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}

def error (β : ℝ) (k : ℤ) (t x y : ℕ) :=
  residual (fun i => leafLog β k i x y) (bareList k β x y) t

def cost (β : ℝ) (k : ℤ) (t x y : ℕ) :=
  2*leafLog β k t x y - leafLog β k (2*t) x y

lemma error_nn (p : 0 ≤ β) (q : 2 ≤ t) (k : ℤ) (x y : ℕ) : 0 ≤ error β k t x y :=
  residual_nn (bare_valid k _ _ p) q

lemma error_anti (p : 0 ≤ β) (q : 2 ≤ t) (v : t ≤ n) (k : ℤ) (x y : ℕ) :
    error β k n x y ≤ error β k t x y :=
  residual_anti (bare_valid k _ _ p) q v

lemma cost_bounds (p : 0 ≤ β) (q : 2 ≤ t) (k : ℤ) (x y : ℕ) :
    error β k t x y ≤ cost β k t x y ∧ cost β k t x y ≤ 2*error β k t x y := by
  have a := error_nn p (show 2 ≤ 2*t by omega) k x y
  have b := error_anti p q (show t ≤ 2*t by omega) k x y
  unfold cost error at *
  unfold residual at *
  push_cast at *
  constructor <;> linarith only [a,b]

theorem cross_x (p : 0 ≤ β) (q : 2 ≤ t) (e : t ≤ x) (k : ℤ) (y : ℕ) :
    (t:ℝ)*error β k t x y ≤ (x:ℝ)*(2*error β k t t y + error β k t y (2*t)) := by
  have a := (density_bounds (bare_valid k y t p) q e).1
  have b := (density_bounds (bare_valid k y (2*t) p) q e).2
  change _ ≤ (x:ℝ)*error β k t y (2*t) at b
  have u := mul_le_mul_of_nonneg_left (cost_bounds p q k x y).1 (Nat.cast_nonneg (α:=ℝ) t)
  have v := mul_le_mul_of_nonneg_left (cost_bounds p q k t y).2 (Nat.cast_nonneg (α:=ℝ) x)
  unfold cost at u v
  rw [log_cycle β k t x y,log_cycle β k (2*t) x y] at u
  rw [log_cycle β k t t y,log_cycle β k (2*t) t y] at v
  linarith only [a,b,u,v]

theorem cross_y (p : 0 ≤ β) (q : 2 ≤ t) (e : t ≤ y) (k : ℤ) (x : ℕ) :
    (t:ℝ)*error β k t x y ≤ (y:ℝ)*(2*error β k t x t + error β k t (2*t) x) := by
  have a := (density_bounds (bare_valid k t x p) q e).1
  have b := (density_bounds (bare_valid k (2*t) x p) q e).2
  change _ ≤ (y:ℝ)*error β k t (2*t) x at b
  have u := mul_le_mul_of_nonneg_left (cost_bounds p q k x y).1 (Nat.cast_nonneg (α:=ℝ) t)
  have v := mul_le_mul_of_nonneg_left (cost_bounds p q k x t).2 (Nat.cast_nonneg (α:=ℝ) y)
  unfold cost at u v
  rw [← log_cycle β k y t x,← log_cycle β k y (2*t) x] at u
  rw [← log_cycle β k t t x,← log_cycle β k t (2*t) x] at v
  linarith only [a,b,u,v]

#print axioms error_nn
#print axioms error_anti
#print axioms cost_bounds
#print axioms cross_x
#print axioms cross_y

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
