import LoopTimeRates
/-!
# Summing the geometric mask errors without a logarithm of the mesh
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

variable {K a : ℝ}

lemma rate_half (n : ℕ) : rate (n+1) = rate n / 2 := by rw [rate,rate,pow_succ]; ring

lemma rate_small : Tendsto rate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

lemma accumulated (u : ℕ → ℂ) (b : 0 ≤ K) (h : 1 ≤ a)
    (z : ‖u 0‖ ≤ 2*K*a)
    (e : ∀ n : ℕ, ‖u (n+1)-u n‖ ≤ 2*K*(a+n+1)*rate n) (n : ℕ) :
    ‖u n‖ ≤ (6*a+8)*K := by
  have t (m : ℕ) : ‖u m‖ + 4*K*(a+m+2)*rate m ≤ (6*a+8)*K := by
    induction m with
    | zero => rw [rate,pow_zero,Nat.cast_zero]; linarith only [z]
    | succ m ih =>
      have g := norm_le_norm_sub_add (u (m+1)) (u m)
      rw [rate_half,Nat.cast_succ]
      linarith only [ih,g,e m]
  have w := zero_le_one.trans h
  exact (le_add_of_nonneg_right (show 0 ≤ 4*K*(a+n+2)*rate n from
    mul_nonneg (by positivity) (rate_pos _).le)).trans (t n)

theorem geometric_bound (u : ℕ → ℂ) (x : ℂ) (b : 0 ≤ K) (h : 1 ≤ a)
    (z : ‖u 0‖ ≤ 2*K*a)
    (e : ∀ n : ℕ, ‖u (n+1)-u n‖ ≤ 2*K*(a+n+1)*rate n)
    (v : ∀ n : ℕ, ‖u n - x‖ ≤ 4 * rate n) :
    ‖x‖ ≤ (6*a+8)*K := by
  have p : Tendsto (fun n => ‖u n-x‖) atTop (𝓝 0) := by
    have q := rate_small.const_mul 4
    rw [mul_zero] at q
    exact squeeze_zero (fun _ => norm_nonneg _) v q
  have k : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact p
  exact le_of_tendsto' k.norm (accumulated u b h z e)

def prefactor (β : ℝ) (L : ℕ) := 2304*(L:ℝ)^2/β

lemma constants (β c : ℝ) (L n : ℕ) (e : ℝ) (b : 0 < β) (h : 0 ≤ c) :
    288 * ((L:ℝ) * Real.sqrt (4 * radius β c L n))^2 * e =
      prefactor β L * (base c L + n) * e := by
  have a := radius_pos b h L n
  rw [mul_pow,Real.sq_sqrt (by positivity),radius,prefactor]
  ring

lemma combine {n : ℕ} {a K : ℝ} (h : 1 ≤ a) (p : 0 ≤ K) :
    K*(a+↑(n+1:ℕ))*(rate (n+1)+rate n) ≤ 2*K*(a+n+1)*rate n := by
  rw [Nat.cast_succ,← add_assoc,rate_half]
  have b := zero_le_one.trans h
  have z := rate_pos n
  exact le_trans (mul_le_mul_of_nonneg_left (show rate n/2 + rate n ≤ 2*rate n by linarith)
    (show 0 ≤ K*(a+n+1) by positivity)) (le_of_eq (by ring))

end Ribbon

#print axioms Ribbon.rate_half
#print axioms Ribbon.rate_small
#print axioms Ribbon.accumulated
#print axioms Ribbon.geometric_bound
#print axioms Ribbon.constants
#print axioms Ribbon.combine

end YMCS.Torus.WilsonLoop.Time
