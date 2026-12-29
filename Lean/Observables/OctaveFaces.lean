import OctaveChord

/-!
# Read the same intermediate box in three cyclic orders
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

def mixed (F : Box) (d : ℕ) (t : ℝ) := F t (q*t) (2*t) - log d

lemma mixed_upper (a : Trace F) (h : 0 < t)
    (x : Straight F d t e) (z : Straight F d (2*t) e) :
    mixed F d t ≤ (2-q)*(2*level F d t)+(q-1)*(level F d (2*t)/2)+e := by
  have i := mul_pos q_pos h
  have j := mul_pos two_pos h
  have u := q_range
  have p := (abs_le.mp (x 2 (by norm_num) (by norm_num))).2
  have r := (abs_le.mp (z (1/2) (by norm_num) (by norm_num))).2
  unfold residual at p r
  rw [show 1/2*(2*t) = t by ring] at r
  have m := chord a h j h one_pos (by norm_num : (1:ℝ)<2)
    (by linarith only [u.1] : 1 ≤ q) (by linarith only [u.2])
  rw [one_mul,a.turn i j h,a.turn h j h,a.turn j j h,a.turn h h j] at m
  unfold mixed
  linarith only [m,mul_le_mul_of_nonneg_left p (by linarith only [u.2] : 0 ≤ 2-q),
    mul_le_mul_of_nonneg_left r (by linarith only [u.1] : 0 ≤ q-1)]

lemma mixed_left (a : Trace F) (h : 0 < t)
    (y : Straight F d (q*t) e) (z : Straight F d (2*t) e) :
    q*level F d (q*t) - (2-q)/2*level F d (2*t) - q*e ≤ (2-q)*mixed F d t := by
  have i := mul_pos q_pos h
  have j := mul_pos two_pos h
  have u := q_range
  have p := (abs_le.mp (y q (by linarith only [u.1]) (by linarith only [u.2]))).1
  have r := (abs_le.mp (z (q/2) (by linarith only [u.1]) (by linarith only [u.2]))).2
  unfold residual at p r
  rw [←mul_assoc,q_sq] at p
  rw [show q/2*(2*t) = q*t by ring] at r
  have m := chord a h i j one_pos (by norm_num : (1:ℝ)<2)
    (by linarith only [u.1] : 1 ≤ q) (by linarith only [u.2])
  rw [one_mul,a.turn i i j,a.turn j i j,a.turn j j i] at m
  unfold mixed
  linarith only [m,p,mul_le_mul_of_nonneg_left r (by linarith only [u.1] : 0 ≤ q-1),
    congrArg (fun b : ℝ => b*level F d (2*t)) q_sq]

lemma mixed_right (a : Trace F) (h : 0 < t)
    (x : Straight F d t e) (y : Straight F d (q*t) e) :
    q/2*level F d (q*t) - (2*q-2)*level F d t - (3-q)*e ≤ (q-1)*mixed F d t := by
  have i := mul_pos q_pos h
  have j := mul_pos two_pos h
  have u := q_range
  have p := (abs_le.mp (y (q/2) (by linarith only [u.1]) (by linarith only [u.2]))).1
  have r := (abs_le.mp (x q (by linarith only [u.1]) (by linarith only [u.2]))).2
  unfold residual at p r
  rw [show q/2*(q*t) = t by linarith only [congrArg (fun b : ℝ => b*t) q_sq]] at p
  have m := chord a h h i one_pos (by norm_num : (1:ℝ)<2)
    (by linarith only [u.1] : 1 ≤ q) (by linarith only [u.2])
  rw [one_mul,a.turn i h i,a.turn i i h,a.turn h h i,←a.turn h i j] at m
  unfold mixed
  linarith only [m,p,mul_le_mul_of_nonneg_left r (by linarith only [u.2] : 0 ≤ 2-q),
    congrArg (fun b : ℝ => b*level F d t) q_sq]

#print axioms mixed_upper
#print axioms mixed_left
#print axioms mixed_right

end YMCS.Five.Exterior.Slab.SquareSequence
