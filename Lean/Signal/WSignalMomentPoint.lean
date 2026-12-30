import WSignalDirected
/-!
# Pointwise lower bound on every even tilted moment
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {r w s ε : ℝ} {μ : FiniteMeasure ℝ} {G : ℝ → ℝ}
    (h : 0 < r) (v : 0 < w) (t : s ∈ interval)

include t h in
lemma moment_estimate (n : ℕ) (x : ℝ) :
    (Set.Ioo (-w) (-r)).indicator (fun _ => r^(2*n)*Real.exp (-w/2)) x ≤
      x^(2*n)*Real.exp (s*x) := by
  by_cases l : x ∈ Set.Ioo (-w) (-r)
  · rw [Set.indicator_of_mem l]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    · rw [pow_mul,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [l.2]) _
    · rw [Real.exp_le_exp]
      have j : x < 0 := l.2.trans (neg_neg_of_pos h)
      linarith only [l.1,mul_le_mul_of_nonpos_right t.2.le j.le]
  rw [Set.indicator_of_notMem l,pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le

#print axioms moment_estimate
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
