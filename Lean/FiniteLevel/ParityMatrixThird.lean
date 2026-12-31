import ParityMatrixBound
/-!
# Double contraction of a quadratic phase and two centered marks
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
variable {f : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ} {B R : ℝ}
variable {g : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ}

lemma shift_axis (x y : Noise) (q : QuadPoly f) :
    Wick.shift (rankOne ℝ y x) f = fun z => ⟪vector q y,z⟫ * ⟪x,z⟫ := by
  funext z
  rw [Wick.shift,rankOne_apply,map_smul,smul_eq_mul,q.2.derivative q.1,pair,cross_symm,mul_comm]

lemma flip (u v : Noise → ℝ) :
    cov (stdGaussian Noise) u v = cov (stdGaussian Noise) v u := by
  simp only [cov,mul_comm]

def pairThird (q : QuadPoly f) (p : QuadPoly g) (x y : Noise) :=
  crossTerm f (vector p y) x + crossTerm g (vector q y) x

theorem rank_third (x y : Noise) (q : QuadPoly f) (p : QuadPoly g) :
    third (stdGaussian Noise) (fun z => ⟪x,z⟫ * ⟪y,z⟫) f g =
      pairThird q p x y := by
  have v : (fun z => ⟪x,z⟫ * ⟪y,z⟫) = Wick.Q (rankOne ℝ y x) := by
    funext z
    rw [Wick.Q,rankOne_apply,real_inner_smul_right,real_inner_comm z,real_inner_comm z y]
  rw [v,Wick.third_shift _ q.1 p.1,shift_axis _ _ p,shift_axis _ _ q,flip f,flip g,
    cross_cov q.1 q.2,cross_cov p.1 p.2]
  rfl

lemma rank_cov_sum {H : Noise → ℝ} (d : QuadPoly H) (z : H 0 = 0) (p : Poly f) :
    2 * count ι * cov (stdGaussian Noise) H f = ∑ w : Tests ι, cov (stdGaussian Noise)
      (fun X => ⟪vector d (probe w),X⟫ * ⟪probe w,X⟫) f := by
  have a (w : Tests ι) : Poly (fun X => ⟪vector d (probe w),X⟫ * ⟪probe w,X⟫) :=
    (Poly.lin (innerSL ℝ _)).mul (.lin (innerSL ℝ _))
  simp only [cov]
  rw [mul_sub,← mul_assoc,← integral_const_mul (2*count ι),← integral_const_mul (2*count ι)]
  simp_rw [← mul_assoc (2*count ι) (H _),polar d z,sum_mul]
  rw [integral_finsetSum _ (fun w _ => ((a w).mul p).integrable _),
    integral_finsetSum _ (fun w _ => (a w).integrable _),sum_mul,sum_sub_distrib]

theorem third_sum {H : Noise → ℝ} (d : QuadPoly H) (z : H 0 = 0)
    (q : QuadPoly f) (p : QuadPoly g) :
    2 * count ι * third (stdGaussian Noise) H f g =
      ∑ w : Tests ι, pairThird q p (vector d (probe w)) (probe w) := by
  simp_rw [← rank_third _ _ q p,third]
  rw [mul_sub,mul_sub,mul_left_comm (2*count ι) (∫ X, f X ∂stdGaussian Noise),
    ← mul_assoc _ (cov _ H f),rank_cov_sum d z (q.1.mul p.1),rank_cov_sum d z p.1,
    rank_cov_sum d z q.1,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib]

#print axioms rank_third
#print axioms third_sum
end Signs
end YMCS.Curvature.Block.Matching
end
