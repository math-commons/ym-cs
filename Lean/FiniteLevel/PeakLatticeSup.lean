import PeakLatticeCube
/-!
# Supremum norm covariant shifts on genuine site fields
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
abbrev Uniform (M : Shape) := Site M → Colour.Triple

def direct (U : Field M) (i : Axis) : Uniform M ≃ₗᵢ[ℝ] Uniform M where
  toFun v x := Colour.adjoint (U (x,i)) (v (x + Prediction.d M i))
  invFun v x := (Colour.adjoint (U (x-Prediction.d M i,i))).symm (v (x-Prediction.d M i))
  left_inv v := by ext x j; simp
  right_inv v := by ext x j; simp
  map_add' v w := by funext x; exact map_add (Colour.adjoint _) _ _
  map_smul' a v := by funext x; exact map_smul (Colour.adjoint _) _ _
  norm_map' v := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
      change ‖Colour.adjoint (U (x,i)) (v (x + Prediction.d M i))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact norm_le_pi_norm _ _
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
      have z₀ := norm_le_pi_norm
        (fun y => Colour.adjoint (U (y,i)) (v (y + Prediction.d M i))) (x - Prediction.d M i)
      rwa [LinearIsometryEquiv.norm_map,sub_add_cancel] at z₀

lemma direct_at (U : Field M) (i : Axis) (v : Uniform M) (x : Site M) :
    direct U i v x = Colour.adjoint (U (x,i)) (v (Torus.step x i)) := rfl

theorem Cap.uniform (f : Cap U h) (hh : 0 < h) (i j : Axis) :
    Curved h (direct U i) (direct U j) 2 := by
  intro v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  have eq : direct U i (direct U j v) x =
      Colour.adjoint (Torus.face U x i j) (direct U j (direct U i v) x) :=
    square U i j (WithLp.toLp 2 v) x
  change ‖(h⁻¹)^2 • (direct U i (direct U j v) x - direct U j (direct U i v) x)‖ ≤ _
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have t₀ := norm_le_pi_norm (direct U j (direct U i v)) x
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at t₀
  refine (mul_le_mul_of_nonneg_left (turn_small _ _) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (f x i j) (by norm_num : (0:ℝ) ≤ 2)) t₀
      (norm_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq ?_
  field_simp

#print axioms direct_at
#print axioms Cap.uniform

end YMCS.Peak.Lattice
