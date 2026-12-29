import CompactCalibration

/-!
# From a delayed real-domain comparison to the scalar delay inequality
This step uses only a local return window. Its bound is independent of the
total number of steps and includes the boundary error at the current index.
-/
set_option autoImplicit false
noncomputable section
open Real Finset
namespace YMCS.Marked.FiniteLevel.Depth
variable {i j N d : ℕ} {D : Data} {C : ℝ} {α E : ℕ → ℝ}

def delayCost (d : ℕ) := (d:ℝ) * 2^d

/-- These inequalities are to come from the restricted contraction and its
d-step support property, including the special estimate when the history
starts at index zero. -/
structure Return (D : Data) (N d : ℕ) (E : ℕ → ℝ) : Prop where
  nn : ∀ i, i ≤ N → 0 ≤ D.M i
  window : ∀ i, i < N → D.back i ≤ i ∧ i+1 ≤ D.back i+d
  face : ∀ j, 0 < j → j ≤ N → E j ≤ 1/2
  norm : ∀ i, i < N → D.M (i+1) ≤ D.M i + E (i+1) * D.M (i+1)
  return_mass : ∀ i, i < N → D.M (i+1) ≤ 2*D.T (D.back i) +
    ∑ j ∈ Ioc (D.back i) (i+1), E j * D.M j

lemma Return.growth (a : Return D N d E) {h : ℕ} (v : h ≤ j) (w : j ≤ N) :
    D.M j ≤ 2^(j-h) * D.M h := by
  induction j with
  | zero =>
    have := Nat.eq_zero_of_le_zero v
    subst h; simp
  | succ j ih =>
    by_cases e : h = j+1
    · subst h; simp
    have b := ih (by omega) (by omega)
    rw [show j+1-h = j-h+1 by omega,pow_succ]
    have x := mul_le_mul_of_nonneg_right (a.face (j+1) (by omega) w) (a.nn _ w)
    linarith only [b,a.norm j w,x]

theorem Return.fixed_window (a : Return D N d E) (p : i < N) {e : ℝ} (b : 0 ≤ e)
    (u : ∀ j, D.back i < j → j ≤ i+1 → E j ≤ e) :
    D.M (i+1) ≤ 2*D.T (D.back i) + (delayCost d * e)*D.M (D.back i) := by
  obtain ⟨g,h⟩ := a.window _ p
  have z := a.nn (D.back i) (by omega)
  refine (a.return_mass i p).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _j ∈ Ioc (D.back i) (i+1), e*(2^d*D.M (D.back i)) := by
      refine sum_le_sum fun j q => ?_
      obtain ⟨x,y⟩ := mem_Ioc.mp q
      have k := a.growth x.le (show j ≤ N by omega)
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j-D.back i ≤ d by omega)
      exact (mul_le_mul_of_nonneg_right (u j x y) (a.nn j (by omega))).trans
        (mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right t z)) b)
    _ = (↑(i+1-D.back i):ℝ) * (e*(2^d*D.M (D.back i))) := by
      rw [sum_const,Nat.card_Ioc,nsmul_eq_mul]
    _ ≤ (d:ℝ) * (e*(2^d*D.M (D.back i))) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1-D.back i ≤ d by omega))
        (by positivity)
    _ = _ := by unfold delayCost; ring

lemma window_cost (a : 2^d ≤ C) (q : 4 ≤ α j) :
    delayCost d * exp (-8*C^2 * α j) ≤ exp (-4*C^2 * α j) := by
  have b : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  have h : delayCost d ≤ C^2 := by
    unfold delayCost
    rw [sq]
    exact mul_le_mul (b.trans a) a (by positivity) ((by positivity : (0:ℝ) ≤ 2^d).trans a)
  have y := add_one_le_exp (4*C^2*α j)
  have t : delayCost d ≤ exp (4*C^2*α j) := by
    linarith only [h,y,mul_le_mul_of_nonneg_left q (sq_nonneg C),sq_nonneg C]
  apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

#print axioms Return.growth
#print axioms Return.fixed_window
#print axioms window_cost
end YMCS.Marked.FiniteLevel.Depth
