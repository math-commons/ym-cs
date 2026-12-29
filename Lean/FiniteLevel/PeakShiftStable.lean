import PeakShiftPlace
/-!
# A stability bound for a discrete field with no derivative bound assumed
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
variable {w : I → E} {l : ℝ}
variable {δ z X Y Z : ℝ}
def center (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :=
  ∑ i, ∑ j, -⟪v i, face h (A i) (A j) (v j)⟫

def shiftCost (I : Type) [Fintype I] (h c r : ℝ) :=
  4 * (Fintype.card I:ℝ)^2 * h * c * r

theorem relocate (hh : 0 < h) (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ r)
    (curve : ∀ i j, Curved h (A i) (A j) c) :
    center h A v - curvature h A v ≤ shiftCost I h c r * √(full h A v) := by
  unfold center curvature
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, 4*h*√(full h A v)*c*r := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [neg_sub_neg]
      exact (le_abs_self _).trans ((curve i j).place hh hc (hv i) (hv j)
        (part_le _ _ _ _ _) (part_le _ _ _ _ _) (part_le _ _ _ _ _))
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,shiftCost]; ring

theorem stable (hh : 0 < h) (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ r)
    (curve : ∀ i j, Curved h (A i) (A j) c)
    (s : -δ ≤ m*exterior h A v + center h A v) :
    full h A v ≤ 2*((1+m)*exterior h A v + ‖div h A v‖^2 + δ) +
      (shiftCost I h c r)^2 := by
  have q₀ := relocate hh hc hv curve
  have nn : 0 ≤ full h A v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have z₀ := sq_nonneg (shiftCost I h c r - √(full h A v))
  rw [sub_sq,Real.sq_sqrt nn] at z₀
  linarith only [z₀,s,q₀,identity h A v]

#print axioms relocate
#print axioms stable

end YMCS.Peak.Shift
