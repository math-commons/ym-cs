import DepthLinear

/-! A finite trajectory, charged from its top end only. The first
short interval allows growth and every subsequent block gains 7/8. -/
set_option autoImplicit false
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} {P S : ∀ i, Map (M i) (M (i+1))}
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {x : ∀ i, Family (M i)}
    {K₀ L K C d : ℝ} {h : ℕ} {D E η : ℝ}

open Filter Topology

def allowance (A : ℝ) (h : ℕ) (D : ℝ) (i : ℕ) :=
  (7/8:ℝ)^(i/h) * (A+2)^min i h * D

lemma allowance_pos (a : 0 ≤ A) (d : 0 < D) (h i : ℕ) :
    0 < allowance A h D i := by unfold allowance; positivity

lemma allowance_start (A D : ℝ) (h : ℕ) : allowance A h D 0 = D := by
  simp [allowance]

lemma allowance_short (j : n+1 < h) :
    allowance A h D (n+1) = (A+2)*allowance A h D n := by
  have i : n < h := by omega
  rw [allowance,allowance,min_eq_left j.le,min_eq_left i.le,Nat.div_eq_of_lt j,Nat.div_eq_of_lt i,
    pow_zero,pow_succ]
  ring

lemma allowance_back (a : 0 ≤ A) (d : 0 ≤ D) (f : n-h ≤ m) :
    allowance A h D m ≤ (7/8:ℝ)^((n-h)/h) * exposure A h * D := by
  have q : (n-h)/h ≤ m/h := Nat.div_le_div_right f
  have e : (7/8:ℝ)^(m/h) ≤ (7/8:ℝ)^((n-h)/h) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) q
  have b : (A+2)^min m h ≤ (A+2)^h :=
    pow_le_pow_right₀ (by linarith) (min_le_right _ _)
  unfold allowance exposure
  exact mul_le_mul_of_nonneg_right (mul_le_mul e b (by positivity) (by positivity)) d

lemma allowance_long (p : 0 < h) (k : h ≤ n) :
    allowance A h D n = (7/8:ℝ)*((7/8:ℝ)^((n-h)/h)*exposure A h*D) := by
  have q : n/h = (n-h)/h+1 := by
    conv_lhs => rw [← Nat.sub_add_cancel k]
    rw [Nat.add_div_right _ p]
  rw [allowance,min_eq_right k,q,pow_succ,exposure]
  ring

lemma allowance_blocks (p : 0 < h) (a : 0 ≤ A) (d : 0 ≤ D) (i : ℕ) :
    allowance A h D (i*h) ≤ (7/8:ℝ)^i * exposure A h * D := by
  rw [allowance,Nat.mul_div_cancel _ p,exposure]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (min_le_right _ _)) (by positivity)) d

structure Segment (hs : 0 < s) (ρ A D η : ℝ) (h : ℕ)
    (S : ∀ i, Map (M i) (M (i+1))) (m n : ℕ) (x : ∀ i, Family (M i)) : Prop where
  live : ∀ i, m ≤ i → i ≤ n → RealStored hs ρ (allowance A h D (i-m)) (x i)
  cost : ∀ i, m ≤ i → i < n →
    fits hs (x (i+1) - (S i).run (x i)) (η * allowance A h D (i-m))

lemma Window.short_charge (u : Window s A ε K₀ L K C d h)
    {H G : Shape} {P S : Map H G} (c : CloseMaps hs A ε P S)
    (no : 0 ≤ η) (slack : exposure A h * η ≤ 1/8)
    {x : Family H} {y : Family G} (nd : 0 ≤ D)
    (old : fits hs x D) (res : fits hs (y - S.run x) (η*D)) :
    fits hs y ((A+2)*D) := by
  have t := fits_plus res (fits_plus (c.diff x D nd old) (c.map x D nd old))
  rw [sub_add_cancel,sub_add_cancel] at t
  have e := exposure_one u.propagation h
  have a : η ≤ 1/8 := (le_mul_of_one_le_left no e).trans slack
  have b : A*ε ≤ 1/4 :=
    (le_mul_of_one_le_left (mul_nonneg u.propagation u.drift) e).trans u.small
  exact fits_weaken t (by
    linarith only [nd,mul_le_mul_of_nonneg_right a nd,mul_le_mul_of_nonneg_right b nd])

end
end YMCS.AnalyticHistory
