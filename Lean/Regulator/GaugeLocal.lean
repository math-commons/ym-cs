import GaugeAtlas
import GaugeWeight
import GaugeSlide
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real
variable (G : Fin 4 → Box → SU)

lemma Grid.single (f : flat r U) (j : Fin 4) (x : Site M) (i : Axis)
    (l : P.origin j (Torus.step x i) = P.origin j x)
    (q : P.delta j (Torus.step x i) = P.delta j x + tick i) :
    op.d ((P.atlas U).turn G x j * U (x,i)) ((P.atlas U).turn G (Torus.step x i) j) ≤
      66*h * √(2*r) := by
  simp only [Atlas.turn,atlas,ref,carry,l,q,mul_assoc,op.left]
  have e := slide U f (place M (P.origin j x)) (P.delta j x) i
  rw [Links.join,route_end,P.reach,Links.along,Links.along,mul_one] at e
  rw [← mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_right (P.cost j.isLt x) (sqrt_nonneg _))

lemma Grid.summand (f : flat r U) (j : Fin 4) (x : Site M) (i : Axis) :
    ‖P.weight x j • ((P.atlas U).turn G x j * U (x,i)).val -
      P.weight (Torus.step x i) j • ((P.atlas U).turn G (Torus.step x i) j).val‖ ≤
      66*h * √(2*r) + 1/(h:ℝ) := by
  rcases P.shift j x i with ⟨l,q,b,c⟩|⟨b,c⟩
  · exact compare_weight ((P.full x).1 j) (P.lip _ _ j b c) (P.single U G f j x i l q)
  · simp only [weight,b,c,Nat.cast_zero,zero_div,zero_smul,sub_self,norm_zero]
    positivity

def Grid.mix (P : Grid M h) (U : Field M) (G : Fin 4 → Box → SU) (x : Site M) :=
  lin ((P.atlas U).turn G x) (P.weight x)

lemma Grid.mixed_edge (f : flat r U) (x : Site M) (i : Axis) :
    ‖P.mix U G x * (U (x,i)).val - P.mix U G (Torus.step x i)‖ ≤
      4*(66*h * √(2*r) + 1/(h:ℝ)) := by
  rw [mix,mix,lin_mul,lin,lin,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  convert (sum_le_sum (s := univ) fun j _ => P.summand U G f j x i) using 1
  simp [nsmul_eq_mul,mul_add]

end
end YMCS.Torus.GaugeCover
