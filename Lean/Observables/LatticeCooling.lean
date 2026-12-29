import DiagonalExact

/-!
# Quadratic improvement of the finite one-state thermal error at doubled time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}

lemma residual_sum (h : Stress.TwoStep D X) (p : 2 ≤ t) :
    HasSum (fun i => unitWeight X (i+1) ^ t) (exp (residual D X t)-1) := by
  have v := (hasSum_nat_add_iff' 1).mpr (Stress.normalize_sum h p)
  rw [residual,exp_sub,exp_nat_mul,exp_log h.top]
  simpa only [sum_range_one,unitWeight,div_self h.top.ne',one_pow] using v

theorem squared (h : Stress.TwoStep D X) (p : 2 ≤ t) :
    exp (residual D X (2*t))-1 ≤ (exp (residual D X t)-1)^2 := by
  have b := residual_sum h p
  have a := residual_sum h (show 2 ≤ 2*t by omega)
  rw [sq]
  refine hasSum_le (fun i => ?_) a (b.mul_right _)
  have u (j : ℕ) : 0 ≤ unitWeight X (j+1) ^ t :=
    pow_nonneg (div_nonneg (h.1 _) h.top.le) _
  have e := (b.summable.le_tsum i (fun j _ => u j)).trans_eq b.tsum_eq
  rw [mul_comm 2 t,pow_mul,sq]
  exact mul_le_mul_of_nonneg_left e (u i)

theorem cooled (h : Stress.TwoStep D X) (p : 2 ≤ t) (u : residual D X t ≤ 1/2) :
    residual D X (2*t) ≤ 4*(residual D X t)^2 := by
  have a := residual_nn h p
  have b := exp_estimate a u
  have c : 0 ≤ exp (residual D X t)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr a)
  have q := pow_le_pow_left₀ c (show exp (residual D X t)-1 ≤ 2*residual D X t by linarith) 2
  nlinarith only [q,squared h p,add_one_le_exp (residual D X (2*t))]

lemma density_bounds (h : Stress.TwoStep D X) (p : 2 ≤ t) (v : t ≤ n) :
    0 ≤ (n:ℝ)*D t - (t:ℝ)*D n ∧ (n:ℝ)*D t - (t:ℝ)*D n ≤ n*residual D X t := by
  have a := residual_anti h p v
  have b := residual_nn h (p.trans v)
  have d : (t:ℝ)*residual D X n ≤ (n:ℝ)*residual D X t :=
    mul_le_mul (by exact_mod_cast v) a b (by positivity)
  have e : 0 ≤ (t:ℝ)*residual D X n := by positivity
  unfold residual at *
  constructor <;> linarith only [d,e]

#print axioms residual_sum
#print axioms squared
#print axioms cooled
#print axioms density_bounds

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
