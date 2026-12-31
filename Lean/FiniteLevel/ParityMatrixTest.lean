import ParityMatrixRow
/-!
# A finite sign expansion for an arbitrary noise quadratic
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

abbrev Tests (ι : Type) := Axis × (ι → Bool)
def probe (w : Tests ι) : Noise := inject w.1 (sign w.2)

lemma probe_size (w : Tests ι) : ‖(probe w).ofLp‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact (inject_norm w.1 (sign w.2) i).trans_le (sign_abs w.2 i).le

lemma axis_recover (x y : Noise) (c : Axis) :
    (∑ s : ι → Bool, ⟪inject c (sign s),x⟫ * ⟪inject c (sign s),y⟫) =
      count ι * ∑ i, x i c * y i c := by
  simp_rw [inject_inner,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_right_comm (sign _ i) (x i c)]
  rw [← sum_mul,recover]
  ring

theorem restore (x y : Noise) :
    (∑ w : Tests ι, ⟪probe w,x⟫ * ⟪probe w,y⟫) = count ι * ⟪x,y⟫ := by
  rw [Fintype.sum_prod_type,PiLp.inner_apply]
  simp only [probe,axis_recover,Torus.WilsonLoop.Marked.Ball.unpack]
  rw [← mul_sum,sum_comm]

theorem polar (q : QuadPoly f) (h : f 0 = 0) (z : Noise) :
    (2 * count ι) * f z =
      ∑ w : Tests ι, ⟪vector q (probe w),z⟫ * ⟪probe w,z⟫ := by
  have e (w : Tests ι) : ⟪vector q (probe w),z⟫ = ⟪probe w,vector q z⟫ := by
    rw [pair,cross_symm,← pair q,real_inner_comm]
  simp_rw [e]
  rw [restore,pair,crossTerm,h]
  have b := q.2 z z
  rw [sub_self,h] at b
  linear_combination -(count ι)*b

#print axioms probe_size
#print axioms restore
#print axioms polar
end Signs
end YMCS.Curvature.Block.Matching
end
