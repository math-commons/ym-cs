import ParityTransport

/-!
# Exact first variation of the finite Gaussian clover pair

Both clovers use the existing Maxwell noise. Vary the 0 component at
the positive-time point in the specified potential direction. The odd
part of the square is linear and has two equal cross terms per color.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
open Fourier
variable {N n : ℕ}

lemma split (p : 0 < N) (n : ℕ) (c d : Color) :
    Ortho (vector rowX N n c) (vector variation N n c)
      (vector rowX N 0 d) (vector rowY N 0 d) := by
  constructor
  · simp [inner_real (le_refl n),cov_zero]
  · exact orthogonal p _ _ _ _
  · rw [real_inner_comm]
    simp only [inner_real (Nat.zero_le n),Nat.sub_zero]
    rw [show cov variation rowX N n = 0 by
      simp [cov,transform3,symbol,gram,variation,rowX,Fin.sum_univ_three]]
    simp
  exact orthogonal p _ _ _ _

def cross (N n : ℕ) (z : Noise N) :=
  mixed (vector rowX N n) (vector variation N n) z * axialField N 0 z

lemma cross_integrable (p : 0 < N) (n : ℕ) :
    Integrable (fun z => cross N n z) (stdGaussian (Noise N)) := by
  simp only [cross,axialField,mixed,sum_mul]
  simp only [mul_sum]
  change Integrable (fun z => ∑ c, ∑ d, quad (vector rowX N n c) (vector variation N n c)
    (vector rowX N 0 d) (vector rowY N 0 d) z) (stdGaussian (Noise N))
  exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
    (split p n c d).integrable

theorem cross_mean (p : 0 < N) (n : ℕ) :
    (∫ z, cross N n z ∂stdGaussian (Noise N)) =
      3 * (cov rowX rowX N n).re * (cov variation rowY N n).re := by
  simp only [cross,axialField,mixed,sum_mul]
  simp only [mul_sum]
  change ∫ z, ∑ c, ∑ d, quad (vector rowX N n c) (vector variation N n c)
    (vector rowX N 0 d) (vector rowY N 0 d) z ∂stdGaussian (Noise N) = _
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ => (split p n c d).integrable)]
  have each (c : Color) :
      (∫ z, ∑ d, quad (vector rowX N n c) (vector variation N n c)
         (vector rowX N 0 d) (vector rowY N 0 d) z ∂stdGaussian (Noise N)) =
      (cov rowX rowX N n).re * (cov variation rowY N n).re := by
    rw [integral_finsetSum _ (fun d _ => (split p n c d).integrable),
      sum_congr rfl (fun d _ => (split p n c d).factor)]
    simp [inner_real (Nat.zero_le n),ite_mul]
  rw [sum_congr rfl (fun c _ => each c)]
  simp [Color,mul_assoc]

def square (N n : ℕ) (t : ℝ) (z : Noise N) :=
  ∑ c, (⟪vector rowX N n c,z⟫ + t * ⟪vector variation N n c,z⟫)^2

def contrast (N n : ℕ) (t : ℝ) (z : Noise N) :=
  ((square N n t z - square N n (-t) z)/2) * axialField N 0 z

lemma contrast_eq (t : ℝ) (z : Noise N) :
    contrast N n t z = (2*t) * cross N n z := by
  unfold contrast square cross
  rw [← sum_sub_distrib, sum_div, ← mul_assoc]
  unfold mixed
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun c _ => by unfold bil; ring

def prediction (g : ℝ) (N n : ℕ) :=
  (n:ℝ)^5 * (g*YMCS.Terminal.Band.SlopeSign.slope/4) * (2 * ∫ z, cross N n z ∂stdGaussian (Noise N))

theorem variation_at_zero (g : ℝ) (N n : ℕ) :
    HasDerivAt (fun t => (n:ℝ)^5 * (g*YMCS.Terminal.Band.SlopeSign.slope/4) *
      ∫ z, contrast N n t z ∂stdGaussian (Noise N)) (prediction g N n) 0 := by
  simp_rw [contrast_eq, integral_const_mul]
  simpa only [prediction, mul_one] using
    ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const
      (∫ z, cross N n z ∂stdGaussian (Noise N))).const_mul ((n:ℝ)^5 * (g*YMCS.Terminal.Band.SlopeSign.slope/4)))

theorem six (g : ℝ) (p : 0 < N) (q : 0 < n) :
    prediction g N n = 6 * ((n:ℝ)^3 * (cov rowX rowX N n).re) * response g N n := by
  rw [prediction,cross_mean p,response,kernel_cov q]
  ring

#print axioms cross_integrable
#print axioms cross_mean
#print axioms variation_at_zero
#print axioms six
end YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
end
