import BandTwoPhysical

/-!
# A sequence of spatial squares two steps apart by a factor of two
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

def q := Real.sqrt 2
def scale (R : ℝ) (n : ℕ) := q^n*R
def level (F : Box) (d : ℕ) (t : ℝ) := F t t t - log d
def jump (F : Box) (d : ℕ) (t : ℝ) := level F d (q*t) - 2*q*level F d t

lemma q_sq : q*q = 2 := by rw [← sq,q,sq_sqrt (by norm_num)]

lemma q_range : 7/5 < q ∧ q < 3/2 := by
  have g := Real.sqrt_nonneg 2
  change 0 ≤ q at g
  constructor <;> nlinarith only [g,q_sq]

lemma q_pos : 0 < q := by linarith only [q_range.1]

lemma step (R : ℝ) (n : ℕ) : scale R (n+1) = q*scale R n := by
  rw [scale,scale,pow_succ',mul_assoc]

lemma double_step (R : ℝ) (n : ℕ) : scale R (n+2) = 2*scale R n := by
  rw [step,step,←mul_assoc,q_sq]

lemma scale_pos (h : 0 < R) (n : ℕ) : 0 < scale R n :=
  mul_pos (pow_pos q_pos n) h

lemma scale_top (h : 0 < R) : Tendsto (scale R) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by linarith only [q_range.1] : 1 < q)).atTop_mul_const h

lemma jump_cap (a : Trace F) (h : 0 < t) (d : ℕ) :
    jump F d t ≤ (2*q-1)*log d := by
  have b : t ≤ q*t := le_mul_of_one_le_left h.le (by linarith only [q_range.1])
  have w := dens_anti a h h h b b b
  unfold LimitRank.dens at w
  have k := q_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show q*t*(q*t)*(q*t) = 2*q*(t*t*t) by
      rw [←q_sq]
      ring] at w
  rw [←mul_assoc (F t t t) (2*q)] at w
  have y := le_of_mul_le_mul_right w (show 0 < t*t*t by positivity)
  unfold jump level
  linarith only [y]

#print axioms q_sq
#print axioms q_range
#print axioms q_pos
#print axioms step
#print axioms double_step
#print axioms scale_pos
#print axioms scale_top
#print axioms jump_cap

end YMCS.Five.Exterior.Slab.SquareSequence
