import TileSquare
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

def diff (i : Axis) (f : Site M → ℝ) := shift (d M i) f - f

theorem telescope (i : Axis) (f : Site M → ℝ) :
    ray b i (diff i f) = shift (b • d M i) f - f := by
  funext x
  simp only [ray_eq,Finset.sum_apply,diff,shift,Pi.sub_apply]
  let g := fun j : ℕ => f (x+j • d M i)
  have h := sum_range_sub g b
  simpa only [g,zero_smul,add_zero,succ_nsmul,← add_assoc] using h

lemma side_length (i j : Axis) (f : Site M → ℝ) :
    L (ray b i (ray b j (diff j f))) ≤ (b:ℝ)*(2*L f) := by
  rw [telescope]
  refine (ray_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (minus _ _).trans_eq (by rw [shift_iso,two_mul])

def curl (i j : Axis) (f g : Site M → ℝ) := diff i g - diff j f

theorem boundary (i j : Axis) (f g : Site M → ℝ) :
    L (ray b i (ray b j (curl i j f g))) ≤ (b:ℝ)*(2*(L f+L g)) := by
  rw [curl,map_sub,map_sub,ray_swap i j (diff i g)]
  refine (minus _ _).trans ?_
  exact (add_le_add (side_length j i g) (side_length i j f)).trans_eq (by ring)

theorem tile_curl (A : Blur M N b) (i j : Axis) (f g : Site N → ℝ) :
    √b * L (tile A i j (curl i j f g)) ≤ 2*(L f+L g) := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast A.pos : (0:ℝ) < b)
  rw [← mul_assoc,mul_comm ((b:ℝ)*√b)]
  exact (A.bound (ray b i (ray b j (curl i j f g)))).trans (boundary _ _ _ _)

end
end YMCS.Torus.Squares
