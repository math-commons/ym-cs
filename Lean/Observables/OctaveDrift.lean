import OctaveFaces

/-!
# Two lower estimates for the drift of the subtracted cube logarithm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

lemma slopes (a : Trace F) (h : 0 < t) (x : Straight F d t e)
    (y : Straight F d (q*t) e) (z : Straight F d (2*t) e) :
    (2-q)*jump F d t - (2+2*q)*e ≤ jump F d (q*t) ∧
    (4+q)*jump F d t - (12+8*q)*e ≤ jump F d (q*t) := by
  have u := mixed_upper a h x z
  have v := mixed_left a h y z
  have w := mixed_right a h x y
  have g := q_pos
  have r (s : ℝ) : q*q*s = 2*s := congrArg (fun b => b*s) q_sq
  unfold jump
  rw [←mul_assoc q q t,q_sq]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left u g.le,
      mul_le_mul_of_nonneg_left v (show 0 ≤ q+1 by positivity),
      r (level F d t),r (level F d (2*t)),r (level F d (q*t)),r (mixed F d t),r e]
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 2+2*q by positivity),
    mul_le_mul_of_nonneg_left w (show 0 ≤ 6+4*q by positivity),
    r (level F d t),r (level F d (2*t)),r (level F d (q*t)),r (mixed F d t),r e]

lemma drift_bounds (a : Trace F) (h : 0 < t) (p : 0 ≤ e)
    (x : Straight F d t e) (y : Straight F d (q*t) e) (z : Straight F d (2*t) e) :
    3/4*jump F d t - 24*e ≤ jump F d (q*t) ∧
    2*jump F d t - 24*e ≤ jump F d (q*t) := by
  obtain ⟨c,b⟩ := slopes a h x y z
  have i := q_range.1
  have j := q_range.2
  rcases le_total (jump F d t) 0 with m|m
  · have v := mul_le_mul_of_nonpos_right i.le m
    constructor <;> linarith only [v,c,m,p,mul_le_mul_of_nonneg_right j.le p]
  have v := mul_le_mul_of_nonneg_right i.le m
  constructor <;> linarith only [v,b,m,p,mul_le_mul_of_nonneg_right j.le p]

#print axioms slopes
#print axioms drift_bounds

end YMCS.Five.Exterior.Slab.SquareSequence
