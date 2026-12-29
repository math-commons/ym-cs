import SmallCube
/-!
# A positive first-cube count and a common absolute error in bulk units
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Torus.ShortTrace
variable {r x y z : ℕ} {F : Logs} {t e : ℝ}

def baseError (r : ℕ) := 8*((r:ℝ)+1)*tolerance r
def tiny : ℝ := 1 / 2^26

lemma tol_small (r : ℕ) : tolerance r ≤ 1/16 := by
  have v : 1 ≤ ((r:ℝ)+1)^9 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact one_div_le_one_div_of_le (by norm_num) (show (16:ℝ) ≤ 2^120*((r:ℝ)+1)^9 by
    linarith only [v])

lemma base_pos (r : ℕ) : 0 < baseError r :=
  mul_pos (by positivity) (tol_pos _)

lemma comparison (q : 0 < e) (p : e ≤ 1/16) (v : -7*e ≤ t) (u : t ≤ e) :
    1 - 7*e ≤ exp t ∧ exp t ≤ 1 + 2*e := by
  have a := add_one_le_exp t
  have l := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,neg_add_cancel,exp_zero] at l
  have w := mul_le_mul_of_nonneg_right u (exp_pos t).le
  have h : exp t ≤ 2 := by
    linarith only [l,w,mul_le_mul_of_nonneg_right p (exp_pos t).le]
  exact ⟨by linarith only [v,a],by linarith only [l,w,mul_le_mul_of_nonneg_left h q.le]⟩

lemma scaled_primed (F : Logs) (s : Shape3) :
    primed F s = exp (offset F) * exp (errorAt F s) := by
  unfold primed errorAt
  rw [← exp_add,add_sub_cancel]

theorem prime_cube (a : Fit F r) (c : CyclicLogs F) (b : PowerLines F)
    (i : Small x) (j : Small y) (k : Small z) :
    |primed F (x,y,z) - exp (offset F)| ≤ baseError r := by
  obtain ⟨h,g⟩ := first_box a c b i j k
  obtain ⟨v,u⟩ := comparison (tol_pos r) (tol_small r) h g
  have t := (exp_pos (offset F)).le
  have w : exp (offset F) ≤ (r:ℝ)+1 := a.count.trans (by linarith)
  have d := mul_le_mul_of_nonneg_right w (tol_pos r).le
  have f := mul_nonneg t (tol_pos r).le
  rw [scaled_primed,baseError,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left v t,
    mul_le_mul_of_nonneg_left u t,d,f]

theorem count_lower (a : Fit F r) (c : CyclicLogs F) (b : PowerLines F) :
    1/2 ≤ exp (offset F) := by
  obtain ⟨h,g⟩ := first_box a c b twoSmall (x:=2) (y:=1) (z:=1)
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
  have l := (comparison (tol_pos r) (tol_small r) h g).1
  have d : (1:ℝ)/2 ≤ exp (errorAt F (2,1,1)) := by linarith only [l,tol_small r]
  obtain ⟨w,z⟩ := b 1 1 one_pos one_pos
  have e := sum_power (Stress.padded_linear z).summable z.1 (by decide : 0 < 2)
  rw [(z.2.2 2 two_pos).tsum_eq,(Stress.padded_linear z).tsum_eq] at e
  have m : primed F (1,1,1) = exp (offset F) := by
    norm_num [primed,offset,vol,little]
  dsimp only at e
  rw [m,scaled_primed,sq] at e
  exact d.trans (le_of_mul_le_mul_left e (exp_pos _))

theorem box_budget (r : ℕ) :
    8^3 * (3*(spanAt r:ℝ)^2)^2 * baseError r ≤ tiny := by
  unfold spanAt baseError tolerance tiny
  push_cast
  field_simp
  ring_nf
  norm_num

#print axioms tol_small
#print axioms comparison
#print axioms scaled_primed
#print axioms prime_cube
#print axioms count_lower
#print axioms box_budget

end FiveBox
end YMCS.Marked.FiniteLevel
