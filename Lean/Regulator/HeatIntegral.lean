import HeatClip
import HeatMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

variable {N b E L : ℝ}

/-- One radial term of the derivative of the log normalizer.
For the clipped test take d n to be the absolute bias after n updates. -/
structure Root (A : Cover I J N) (o : I) (b C E L y : ℝ) where
  rate : 0 ≤ b
  K : ℝ
  prob : 0 < K
  d : ℕ → ℝ
  a : ℕ → I → ℝ
  seq : Updates (A.cell o rate) C K d a
  clip : |y| ≤ d 0 + E / exp (b*N/4)
  lip : cost (A.cell o rate) (a 0) ≤ L*exp (b*N/4)

/-- Apply the update argument at one point of the interpolation only.
The sheet count divides out before charging the base sites. -/
theorem normalizer (A : Cover I J N) (p : 0 ≤ C)
    (f f' : ℝ → ℝ) (g : ℝ → I → ℝ) {s M : ℝ} (hs : 0 < s)
    (size : (Fintype.card I : ℝ) = s*M)
    (cont : ContinuousOn f (Set.Icc 0 1)) (z : f 0 = 0)
    (der : ∀ u ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (f' u) u)
    (slope : ∀ u ∈ Set.Ioo (0:ℝ) 1, s*f' u = ∑ i, g u i)
    (roots : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ i, Nonempty (Root A i b C E L (g u i))) :
    |f 1| ≤ M*((4*C*L+E)*exp (-(b*N/4))) := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one cont der
  rw [z,sub_zero,sub_zero,div_one] at e
  apply le_of_mul_le_mul_left _ hs
  rw [← e,← abs_of_pos hs,← abs_mul,abs_of_pos hs,slope u hu,← mul_assoc,← size]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  obtain ⟨r⟩ := roots u hu i
  exact A.scalar i r.rate r.prob p r.seq r.clip r.lip

end YMCS.Conditioning
end
