import PackSize
/-!
# Converting the compressed aspect into a logarithmic population allowance
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

variable {c : ℝ}

lemma asymptotic (a : 0 < c) (b : c * log 6 < 1) :
    ∀ᶠ r : ℕ in atTop, (threshold r:ℝ) < exp (((r:ℝ)-1)/c) := by
  obtain ⟨d,h⟩ := aspect_bound
  have m : log 6 < 1/c := (lt_div_iff₀ a).mpr (by linarith)
  have u := (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 6)).mp m
  have v : 6/exp (1/c) < 1 := (div_lt_one (exp_pos _)).mpr u
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one d (by positivity) v).const_mul
    ((3:ℝ)^d * exp (1/c))
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with r i j
  have k : (r:ℝ)+2 ≤ 3*r := by
    have l : (1:ℝ) ≤ r := by exact_mod_cast j
    linarith
  refine lt_of_le_of_lt ((h r).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) k _) (by positivity))) ?_
  change (3:ℝ)^d * exp (1/c) * ((r:ℝ)^d * (6/exp (1/c))^r) < 1 at i
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,
    ← exp_nat_mul] at i
  rw [sub_div,exp_sub,lt_div_iff₀ (exp_pos _),mul_pow,show (r:ℝ)/c = r*(1/c) by ring]
  linarith only [i]

def quoteAt (c : ℝ) (n : ℕ) := c*log ((n:ℝ)+1)
def rankAt (c : ℝ) (n : ℕ) := ⌈quoteAt c n⌉₊

lemma quote_grows (a : 0 < c) : Tendsto (quoteAt c) atTop atTop := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact (tendsto_log_atTop.comp t).const_mul_atTop a

lemma covered (c : ℝ) (n : ℕ) : quoteAt c n ≤ testPrice (rankAt c n) :=
  (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))

theorem eventually_fits (a : 0 < c) (b : c * log 6 < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < rankAt c n ∧ threshold (rankAt c n) ≤ n := by
  have t := quote_grows a
  have d : Tendsto (rankAt c) atTop atTop := tendsto_nat_ceil_atTop.comp t
  filter_upwards [d.eventually (asymptotic a b),d.eventually (eventually_gt_atTop 0),
    t.eventually (eventually_ge_atTop 0)] with n i j k
  have l : (rankAt c n:ℝ) < quoteAt c n + 1 := Nat.ceil_lt_add_one k
  have m : ((rankAt c n:ℝ)-1)/c < log ((n:ℝ)+1) := by
    unfold quoteAt at l
    rw [div_lt_iff₀ a]
    linarith
  have v := i.trans ((exp_lt_exp.mpr m).trans_eq (exp_log (by positivity)))
  have w : threshold (rankAt c n) < n+1 := by exact_mod_cast v
  exact ⟨j,Nat.le_of_lt_succ w⟩

#print axioms asymptotic
#print axioms quote_grows
#print axioms covered
#print axioms eventually_fits
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
