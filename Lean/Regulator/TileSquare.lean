import TileRays
import TileActual
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

variable (A : Blur M N b) (B : Blur N P l)

def tile (i j : Axis) : (Site N → ℝ) →ₗ[ℝ] (Site M → ℝ) :=
  A.E.comp ((ray b i).comp (ray b j))

theorem tile_unit (i j : Axis) (f : Site M → ℝ) : tile (Blur.id M) i j f = f := by
  simp [tile,Blur.id,ray_one]

/-- Tile first, take norms afterwards. Multiplicativity needs
covariance of the next average, without reindexing all path offsets. -/
theorem tile_comp (i j : Axis) (f : Site P → ℝ) :
    tile A i j (tile B i j f) = tile (A.comp B) i j f := by
  change A.E (ray b i (ray b j (B.E (ray l i (ray l j f))))) =
    A.E (B.E (ray (b*l) i (ray (b*l) j f)))
  rw [ray_swap (b := l) i j f,ray_blur B,ray_swap (b := b*l) j i,ray_blur B]

/-- First counting bound of (C0b). -/
theorem tile_bound (i j : Axis) (f : Site N → ℝ) :
    L (tile A i j f) ≤ √b * L f := by
  have hb := A.pos
  have a := (ray_bound (b := b) i (ray b j f)).trans
    (mul_le_mul_of_nonneg_left (ray_bound j f) (Nat.cast_nonneg b))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (b:ℝ)*√b)
  refine ((A.bound _).trans a).trans_eq ?_
  have u := sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  calc
    _ = (b:ℝ) * L f * (√b)^2 := by rw [u]; ring
    _ = _ := by ring

/-- On the actual lattice the offsets are exactly the four digits
of the prediction. -/
theorem tile_actual (k : ℕ+) (i j : Axis) (f : Site (fine k M) → ℝ) (y : Site M) :
    tile (actual k M) i j f y =
    (∑ r : Seeds k, ∑ h ∈ range k.val, ∑ a ∈ range k.val,
      f (start k y + YMCS.TreeQuotient.Wave.four (d _) r + h • d _ i + a • d _ j)) /
      Fintype.card (Seeds k) := by
  change average k M (ray k.val i (ray k.val j f)) y = _
  simp only [av_apply,ray_eq,Finset.sum_apply,shift]

end
end YMCS.Torus.Squares
