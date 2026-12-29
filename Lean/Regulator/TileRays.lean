import TileBlur
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

def ray (b : ℕ) (i : Axis) : (Site M → ℝ) →ₗ[ℝ] (Site M → ℝ) where
  toFun f := ∑ j ∈ range b, shift (j • d M i) f
  map_add' f g := by ext; simp [Finset.sum_apply,shift,sum_add_distrib]
  map_smul' t f := by ext; simp [Finset.sum_apply,shift,mul_sum]

lemma ray_eq (i : Axis) (f : Site M → ℝ) :
    ray b i f = ∑ j ∈ range b, shift (j • d M i) f := rfl

lemma ray_one (i : Axis) (f : Site M → ℝ) : ray 1 i f = f := by
  funext
  simp [ray_eq,shift]

theorem ray_bound (i : Axis) (f : Site M → ℝ) :
    L (ray b i f) ≤ (b:ℝ) * L f :=
  by
    rw [ray_eq]
    refine (length_sum _ _).trans_eq ?_
    simp [shift_iso]

lemma ray_shift (i : Axis) (v : Site M) (f : Site M → ℝ) :
    ray b i (shift v f) = shift v (ray b i f) := by
  funext
  simp only [ray_eq,shift,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => congrArg f (add_right_comm _ _ _)

lemma ray_swap (i j : Axis) (f : Site M → ℝ) :
    ray b i (ray l j f) = ray l j (ray b i f) := by
  rw [ray_eq (b := l) j f,map_sum]
  simp_rw [ray_shift]
  rfl

lemma ray_long (i : Axis) (f : Site M → ℝ) :
    ray (b*l) i f = ∑ j ∈ range b, shift ((j*l) • d M i) (ray l i f) := by
  induction b with
  | zero => simp [ray_eq]
  | succ b ih =>
    rw [sum_range_succ,← ih,Nat.succ_mul]
    simp only [ray_eq,sum_range_add]
    congr 1
    funext
    simp only [Finset.sum_apply,shift,add_smul,add_assoc]

theorem ray_blur (A : Blur M N l) (i : Axis) (f : Site N → ℝ) :
    ray b i (A.E (ray l i f)) = A.E (ray (b*l) i f) := by
  rw [ray_eq,ray_long,map_sum]
  exact sum_congr rfl fun j _ => A.shift_many i j _

end
end YMCS.Torus.Squares
