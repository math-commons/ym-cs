import WeightedWilson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Finset Filter Topology
open scoped Classical
namespace YMCS.Radial
open AbsoluteSeries AbsoluteComposition Evaluation SpatialCost RowSubstitution
noncomputable section
variable {I Y : Type*} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) {r : ℝ} (h : 0 ≤ r) (y : Y)

def series (b : ℕ → ℝ) (X : Series I) := ∑' n : ℕ, b (n+1) • X^(n+1)

lemma raise {X : Series I} {u : ℝ} (a : cost (w p h {y}) X ≤ u) (lo : 0 ≤ u) (n : ℕ) :
    cost (w p h {y}) (X^n) ≤ u^n := by
  induction n with
  | zero => simp [oneCost,w]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (attach p h (Set.mem_singleton y) _ _).trans (mul_le_mul ih a (nonneg _ _) (pow_nonneg lo _))

theorem radius {X : Series I} {u : ℝ} (a : cost (w p h {y}) X ≤ u) (lo : 0 ≤ u) (hi : u ≤ 1/2)
    {b : ℕ → ℝ} (k : ∀ n, |b (n+1)| ≤ 1) :
    HasSum (fun n : ℕ => b (n+1) • X^(n+1)) (series b X) ∧
      cost (w p h {y}) (series b X) ≤ 2*u := by
  have t := (hasSum_geometric_of_lt_one lo (by linarith : u < 1)).mul_right u
  have f (n : ℕ) : cost (w p h {y}) (b (n+1) • X^(n+1)) ≤ u^n*u := by
    rw [scaleCost,← pow_succ]
    exact (mul_le_of_le_one_left (nonneg _ _) (k n)).trans (raise p h y a lo _)
  have g := (t.summable.of_norm_bounded (fun n => (boundNorm _ _).trans (f n))).hasSum
  refine ⟨g,(sumLimit _ g t (fun _ => by positivity) f).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lo
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-u)]
  linarith

def sinC (n : ℕ) := (-1:ℝ)^n / (Nat.factorial (2*n+1):ℝ)
def logC (n : ℕ) := (n:ℝ)⁻¹

lemma sin_bound (n : ℕ) : |sinC (n+1)| ≤ 1 := by
  rw [sinC,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_pos _)

lemma log_bound (n : ℕ) : |logC (n+1)| ≤ 1 := by
  rw [logC,abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

lemma reads {X : Series I} {b : ℕ → ℝ}
    (a : HasSum (fun n : ℕ => b (n+1) • X^(n+1)) (series b X))
    (v : Value (I →₀ ℕ)) :
    HasSum (fun n : ℕ => (b (n+1):ℂ) * (evaluate v X)^(n+1)) (evaluate v (series b X)) := by
  have u := (test v).hasSum a
  change HasSum (fun n : ℕ => evaluate v (b (n+1) • X^(n+1))) _ at u
  simp only [map_smul,map_pow,Complex.real_smul] at u
  exact u

end
end YMCS.Radial
