import SpanSpread
/-!
# A polynomial logarithmic demand gives one sixty-fourth of a state of slack
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}
open Arc

lemma charge (r L : ℕ) :
    (degree r / exp (-fee r L))^(r+1)*exp (-budget r L) = (1/128:ℝ)^(r+1) := by
  have p := one_pos.trans_le (degree_one r)
  have v := log_div p.ne' (exp_pos (-fee r L)).ne'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,v,log_exp,log_exp,
    log_div (by norm_num) (by norm_num),log_one,budget,← degree_cast]
  ring

theorem little (a : Short F r t) (p : r ≤ L) (l : t ≤ span (radius r)/8)
    (k : degree r * freeze r (bill L (budget r L))*t ≤ 1/4)
    (i : x ∈ Set.Icc 1 (2*degree L)) (j : y ∈ Set.Icc 1 (2*degree L)) :
    OneSquare.score (fun t => F t x y) (r+1) 1 ≤ (1/128:ℝ)^(r+1) := by
  rw [← paid_score,score_wedge,← charge r L,← degree_cast]
  have b := (le_abs_self _).trans (spread_far a p l (budget_nn _ _) k i j)
  have w := ((paid_trace a.trace r).lists (zero_lt_one.trans_le i.1)
    (zero_lt_one.trans_le j.1)).choose_spec
  have y := zero_le_one.trans (degree_one r)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left y (exp_pos _) (exp_le_exp.mpr (floor a.trace r i j))) _)
    b (wedge_nn w one_pos _) (by positivity)

theorem read_mass (h : HeatList f X)
    (p : OneSquare.score f (r+1) 1 ≤ (1/128:ℝ)^(r+1)) :
    mass (Exterior.thermal X 1) ≤ r + 1/64 := by
  have q := p.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero r))
  have u := (OneSquare.restore h one_pos (Nat.succ_pos _) q).2.trans p
  exact sharpen (by norm_num) (by norm_num) (thermal_list h one_pos)
    (u.trans_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero r)))

#print axioms charge
#print axioms little
#print axioms read_mass
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
