import SeedConstants
/-!
# Two spatial enlargements and one cooling step
The scalar rate bounds the tail and both half-translation odd masses,
all in ground units. The one-side extrapolation remains an explicit input.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

abbrev Rate := ℕ → ℕ → ℕ → ℝ
def OnGrid (r : ℕ) (f : Rate) (t : ℕ) (x : ℝ) :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ widthAt r → 1 ≤ j → j ≤ widthAt r → f t (i*t) (j*t) ≤ x

def Initial (r : ℕ) (f : Rate) :=
  ∀ x y : ℕ, 2 ≤ x → x ≤ spanAt r → Even x → 2 ≤ y → y ≤ spanAt r → Even y →
    f 1 x y ≤ startAt r

def OneSide (r : ℕ) (f : Rate) :=
  ∀ t j : ℕ, 0 < t → Even t → 1 ≤ j → ∀ x : ℝ, 0 ≤ x → axisCost r * x < 1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ widthAt r → f t (i*t) (j*t) ≤ x) →
    ∀ i : ℕ, 1 ≤ i → i ≤ widthAt r → f t (2*i*t) (j*t) ≤ axisCost r*x

structure Rules (r : ℕ) (f : Rate) : Prop where
  nn : ∀ t x y, 0 ≤ f t x y
  flip : ∀ t x y, f t x y = f t y x
  cool : ∀ t x y m : ℕ, 0 < t → 0 < x → 0 < y → 0 < m → f (m*t) x y ≤ (f t x y)^m
  extend : OneSide r f

variable {r t : ℕ} {f : Rate} {x : ℝ}

lemma pad {i : ℕ} (a : 1 ≤ i) (b : i ≤ widthAt r) :
    2 ≤ i*timeAt r ∧ i*timeAt r ≤ spanAt r ∧ Even (i*timeAt r) := by
  refine ⟨?_,(Nat.mul_le_mul_right _ b).trans (covers r),(timeAt_even r).mul_left _⟩
  exact (show 2 ≤ timeAt r by unfold timeAt; omega).trans (Nat.le_mul_of_pos_left _ a)

theorem first_grid (w : Rules r f) (a : Initial r f) :
    OnGrid r f (timeAt r) (startAt r ^ timeAt r) := by
  intro i j p q u v
  obtain ⟨ip,iq,ie⟩ := pad p q
  obtain ⟨jp,jq,je⟩ := pad u v
  have z := w.cool 1 _ _ (timeAt r) one_pos (two_pos.trans_le ip)
    (two_pos.trans_le jp) (timeAt_pos _)
  rw [mul_one] at z
  exact z.trans (pow_le_pow_left₀ (w.nn _ _ _) (a _ _ ip iq ie jp jq je) _)

lemma lower (r : ℕ) : 0 < axisCost r := one_pos.trans_le (axis_lower r)

lemma twice (w : Rules r f) (a : OnGrid r f t x) (p : 0 < t) (e : Even t)
    (u : 0 ≤ x) (s : axisCost r ^ 4 * x < 1)
    (i j : ℕ) (ip : 1 ≤ i) (iq : i ≤ widthAt r) (jp : 1 ≤ j) (jq : j ≤ widthAt r) :
    f t (2*i*t) (2*j*t) ≤ axisCost r * (axisCost r * x) := by
  have m : axisCost r * (axisCost r*x) < 1 := by
    rw [← mul_assoc,← sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (axis_lower r) (show 2 ≤ 4 by decide)) u) s
  have l : axisCost r*x < 1 :=
    (le_mul_of_one_le_left (mul_nonneg (lower r).le u) (axis_lower r)).trans_lt m
  rw [w.flip]
  refine w.extend t (2*i) p e (by omega) _ (mul_nonneg (lower r).le u) m ?_ j jp jq
  intro h hp hq
  rw [w.flip]
  exact w.extend t h p e hp x u l (fun k kp kq => a k h kp kq hp hq) i ip iq

theorem double_grid (w : Rules r f) (a : OnGrid r f t x) (p : 0 < t) (e : Even t)
    (u : 0 ≤ x) (s : axisCost r ^ 4 * x < 1) :
    OnGrid r f (2*t) ((axisCost r * (axisCost r * x))^2) := by
  intro i j ip iq jp jq
  rw [show i*(2*t) = 2*i*t by ring,show j*(2*t) = 2*j*t by ring]
  refine (w.cool _ _ _ 2 p (by positivity) (by positivity) two_pos).trans ?_
  exact pow_le_pow_left₀ (w.nn _ _ _) (twice w a p e u s i j ip iq jp jq) _


def ticks (r j : ℕ) := 2^j * timeAt r
def bound (r : ℕ) : ℕ → ℝ
  | 0 => startAt r ^ timeAt r
  | j+1 => (axisCost r * (axisCost r * bound r j))^2
def scaled (r j : ℕ) : ℝ := axisCost r ^ 4 * bound r j

lemma ticks_pos (r j : ℕ) : 0 < ticks r j :=
  Nat.mul_pos (by positivity) (timeAt_pos r)
lemma ticks_even (r j : ℕ) : Even (ticks r j) := (timeAt_even r).mul_left _
lemma ticks_succ (r j : ℕ) : ticks r (j+1) = 2*ticks r j := by
  unfold ticks; rw [pow_succ]; ring

lemma bound_nn (r j : ℕ) : 0 ≤ bound r j := by
  cases j with
  | zero => rw [bound,seed_exact]; positivity
  | succ j => rw [bound]; exact sq_nonneg _
lemma scaled_nn (r j : ℕ) : 0 ≤ scaled r j := mul_nonneg (by positivity) (bound_nn _ _)
lemma scaled_step (r j : ℕ) : scaled r (j+1) = scaled r j ^ 2 := by
  unfold scaled; rw [bound]; ring
lemma scaled_small (r j : ℕ) : scaled r j < 1 := by
  induction j with
  | zero => exact (cold r).trans_lt (by norm_num)
  | succ j h =>
    rw [scaled_step]
    exact pow_lt_one₀ (scaled_nn r j) h (by decide)

theorem all_grid (w : Rules r f) (a : Initial r f) (j : ℕ) :
    OnGrid r f (ticks r j) (bound r j) := by
  induction j with
  | zero => simpa only [ticks,pow_zero,one_mul,bound] using first_grid w a
  | succ j h =>
    rw [ticks_succ,bound]
    exact double_grid w h (ticks_pos r j) (ticks_even r j) (bound_nn _ _) (scaled_small r j)

theorem at_square (w : Rules r f) (a : Initial r f) (j : ℕ) :
    f (ticks r j) (2*ticks r j) (2*ticks r j) ≤ scaled r j := by
  have n : 2 ≤ widthAt r := by unfold widthAt; omega
  exact (all_grid w a j 2 2 (by decide) n (by decide) n).trans
    (le_mul_of_one_le_left (bound_nn r j) (one_le_pow₀ (axis_lower r)))

theorem scaled_chain (r J : ℕ) {δ : ℝ} (h : 0 ≤ δ) :
    Chain (scaled r) (3/4*(3/4)) δ J :=
  ⟨cold r,fun j _ => scaled_nn r j,fun j _ => by
    rw [scaled_step]; exact le_add_of_nonneg_right h⟩

#print axioms pad
#print axioms first_grid
#print axioms twice
#print axioms double_grid
#print axioms scaled_step
#print axioms scaled_small
#print axioms all_grid
#print axioms at_square
#print axioms scaled_chain

end FiveBox
end YMCS.Marked.FiniteLevel
