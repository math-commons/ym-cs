import RadialRow

open Finset Filter Topology
open scoped Classical
namespace YMCS.Radial
open AbsoluteSeries AbsoluteComposition Evaluation SpatialCost RowSubstitution
noncomputable section
variable {I Y : Type*} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) {r : ℝ} (h : 0 ≤ r) (y : Y)

def sinc (t : ℝ) := if t = 0 then 1 else Real.sin t / t

lemma sine (t : ℝ) :
    HasSum (fun n : ℕ => (sinC (n+1):ℂ) * ((t:ℂ)^2)^(n+1)) ((sinc t:ℂ)-1) := by
  by_cases ht : t = 0
  · subst t
    simp [sinc]
  have k := ((Complex.hasSum_sin t).div_const (t:ℂ))
  have a := (hasSum_nat_add_iff' 1).mpr k
  convert! a using 1
  · funext n
    rw [← pow_mul,pow_succ (t:ℂ) (2*(n+1))]
    simp only [sinC,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,
      Complex.ofReal_one,Complex.ofReal_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr ht]
  · simp [sinc,ht]

lemma logarithm {z : ℂ} (h : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (logC (n+1):ℂ) * z^(n+1)) (-Complex.log (1-z)) := by
  have a := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log h)
  simpa [logC,div_eq_inv_mul] using! a

def jac (X : Series I) := (-2:ℝ) • series logC (-series sinC X)

theorem jac_bound {X : Series I} {u : ℝ} (a : cost (w p h {y}) X ≤ u) (lo : 0 ≤ u) (hi : u ≤ 1/4) :
    cost (w p h {y}) (jac X) ≤ 8*u ∧
    ∀ (v : Value (I →₀ ℕ)) (t : ℝ), evaluate v X = (t:ℂ)^2 →
      Complex.exp (evaluate v (jac X)) = ↑((sinc t)^2) := by
  obtain ⟨c,b⟩ := radius p h y a lo (by linarith) sin_bound
  have z : cost (w p h {y}) (-series sinC X) ≤ 2*u := by
    simpa using (scaleCost (w p h {y}) (series sinC X) (-1)).le.trans
      (mul_le_mul_of_nonneg_left b (abs_nonneg (-1:ℝ)))
  obtain ⟨k,t⟩ := radius p h y z (by positivity) (by linarith) log_bound
  constructor
  · rw [jac,scaleCost,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  intro v x ex
  have sx := reads c v
  rw [ex] at sx
  have r := sx.unique (sine x)
  have l : ‖evaluate v (-series sinC X)‖ < 1 :=
    ((contract v _).trans ((boundNorm _ _).trans z)).trans_lt (by linarith)
  have e := (reads k v).unique (logarithm l)
  have n : 1 - evaluate v (-series sinC X) ≠ 0 := by
    intro q
    rw [← sub_eq_zero.mp q] at l
    simp at l
  have d : 1 - evaluate v (-series sinC X) = ↑(sinc x) := by
    rw [map_neg,r]
    ring
  rw [jac,map_smul,Complex.real_smul,e]
  push_cast
  rw [neg_mul_neg,two_mul,Complex.exp_add,Complex.exp_log n,d,pow_two]

end
end YMCS.Radial
