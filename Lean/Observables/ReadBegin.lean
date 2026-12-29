import ReadThermal

/-!
# Numerical hypotheses at the starting cube and their propagation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Reading
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
variable {J : ℝ}

def unitSize (n : ℕ) := (n:ℝ)/3

lemma size_double (n : ℕ) : unitSize (2*n) = 2*unitSize n := by
  unfold unitSize
  push_cast
  ring

structure Start (P : Period → ℝ) (d n : ℕ) (J ε : ℝ) : Prop where
  trace : Trace (reduced (Stress.rect P) d)
  rank : 0 < d
  size : 0 < n
  growth : 1 ≤ J
  overhead : 129*(d:ℝ)/128 ≤ J^8
  nn : 0 ≤ ε
  small : ε ≤ 1/64
  gain : J^3 * ε ≤ 1/56
  start : defect (reduced (Stress.rect P) d) (unitSize n) ≤ ε

lemma Start.pos (u : Start P d n J ε) : 0 < unitSize n := by
  have := u.size
  unfold unitSize
  positivity

lemma Start.next (u : Start P d n J ε) : Start P d (2*n) J (14*ε^2) := by
  have h : 14*ε^2 ≤ ε := by
    linarith only [mul_le_mul_of_nonneg_right u.small u.nn,u.nn]
  have k := u.size
  have j : 0 ≤ J := zero_le_one.trans u.growth
  refine ⟨u.trace,u.rank,by positivity,u.growth,u.overhead,by positivity,h.trans u.small,
    (mul_le_mul_of_nonneg_left h (by positivity)).trans u.gain,?_⟩
  rw [size_double]
  have i := u.pos
  have m : 0 < 2*unitSize n := by positivity
  have z := square_cool u.trace i (u.start.trans (by linarith only [u.small]))
  have v := pow_le_pow_left₀ (nonneg u.trace i m m) u.start 2
  unfold defect at z ⊢
  linarith only [z,v,sq_nonneg ε]

lemma reduced_change (F : Box) (d : ℕ) (t x y : ℝ) :
    change (reduced F d) t x y = change F t x y := by
  unfold change reduced
  congr 2
  ring

lemma reduced_ratio (p : 0 < d) (F : Box) (t x y : ℝ) :
    ratio F t x y = (d:ℝ)*ratio (reduced F d) t x y := by
  unfold ratio reduced
  rw [show 2*(F t x y-log d) - (F (2*t) x y - log d) =
    (2*F t x y - F (2*t) x y) - log d by ring,exp_sub _ (log d),
    exp_log (by exact_mod_cast p : 0 < (d:ℝ)),mul_div_cancel₀ _ (by positivity)]

#print axioms size_double
#print axioms Start.pos
#print axioms Start.next
#print axioms reduced_change
#print axioms reduced_ratio

end YMCS.Five.Exterior.Slab.Reading
