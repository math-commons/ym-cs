import ParitySignPair
/-!
# Bounding a Gaussian contraction by polarized tests
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {f : E → ℝ} (p : Poly f) (q : QuadraticPart f)
variable {ι : Type} [Fintype ι] (x y : ι → E) {G : E → ℝ} {c : ℝ}

include p q in
theorem cross_sum (h : ∀ z, c * G z = ∑ i, ⟪x i,z⟫ * ⟪y i,z⟫) :
    c * cov (stdGaussian E) G f = ∑ i, crossTerm f (x i) (y i) := by
  have d (i : ι) : Poly (fun z => ⟪x i,z⟫ * ⟪y i,z⟫) :=
    (Poly.lin (innerSL ℝ (x i))).mul (.lin (innerSL ℝ (y i)))
  simp_rw [← cross_cov p q]
  simp only [cov]
  rw [mul_sub,← mul_assoc,← integral_const_mul c,← integral_const_mul c]
  simp_rw [← mul_assoc c (G _),h,sum_mul]
  rw [integral_finsetSum _ (fun i _ => ((d i).mul p).integrable _),
    integral_finsetSum _ (fun i _ => (d i).integrable _),sum_mul,sum_sub_distrib]

include p q in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem cross_test (u v : E) {R B : ℝ} (r : 0 < R)
    (a : |f (u + R • v)| ≤ B * (2*R)^2)
    (b : |f (u - R • v)| ≤ B * (2*R)^2) :
    |crossTerm f u v| ≤ 4*B*R := by
  have e : crossTerm f u (R • v) = R * crossTerm f u v :=
    map_smul (crossLinear p q u) R v
  have t : 2*R * crossTerm f u v = f (u + R • v) - f (u - R • v) := by
    unfold crossTerm at e ⊢
    linarith only [e,q u (R • v)]
  have s := (abs_sub _ _).trans (add_le_add a b)
  rw [← t,abs_mul,abs_of_pos (show 0 < 2*R by positivity)] at s
  exact (mul_le_mul_iff_right₀ (show 0 < 2*R by positivity)).mp (s.trans_eq (by ring))

#print axioms cross_sum
#print axioms cross_test
end YMCS.Curvature.Block.Matching
end
