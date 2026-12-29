import TileRectangle
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}


def offsetPath (G : Field (fine k M)) (w : Seeds k) (x : Site M) :=
  (Torus.links G).along (start k x) (walks k w)

def origin (k : ℕ+) (w : Seeds k) (x : Site M) :=
  start k x + four (d (fine k M)) w

def oneSample (G : Field (fine k M)) (w : Seeds k) : Field M :=
  fun e => (Torus.links G).along (start k e.1) (staple k e.2 w)

lemma arrive (G : Field (fine k M)) (w : Seeds k) (x : Site M) :
    (Torus.links G).endAt (start k x) (walks k w) = origin k w x :=
  congrArg (start k x + ·) (positions (d _) w)

lemma advance (k : ℕ+) (w : Seeds k) (x : Site M) (i : Axis) :
    origin k w (step x i) = origin k w x+k.val • d (fine k M) i := by
  change start k (x+d M i) + _ = _
  rw [Cells.aligned,origin,add_right_comm]

theorem sample_factor (G : Field (fine k M)) (w : Seeds k) (x : Site M) (i : Axis) :
    oneSample G w (x,i) = offsetPath G w x * leg G (origin k w x) i k.val *
      (offsetPath G w (step x i))⁻¹ := by
  change (Torus.links G).along (start k x) (staple k i w) = _
  rw [staple,Links.join,Links.join,arrive,end_segment,← advance,mul_assoc]
  have y := ((Torus.links G).reverse_along (start k (step x i)) (walks k w)).1
  rw [arrive] at y
  exact congrArg (fun v => offsetPath G w x * (leg G (origin k w x) i k.val * v)) y

def corner (U : Field M) (x : Site M) (i j : Axis) := U (x,i) * U (step x i,j)

lemma one_corner (G : Field (fine k M)) (w : Seeds k) (x : Site M) (i j : Axis) :
    corner (oneSample G w) x i j = offsetPath G w x *
      elbow G (origin k w x) i k.val j k.val *
      (offsetPath G w (step (step x i) j))⁻¹ := by
  rw [corner,sample_factor,sample_factor,advance,elbow]
  group

lemma close_corner (U : Field M) (x : Site M) (i j : Axis) :
    face U x i j = corner U x i j * (corner U x j i)⁻¹ := by
  rw [face,corner,corner,_root_.mul_inv_rev,mul_assoc (_ * _)]

lemma corner_distance (G : Field (fine k M)) (w : Seeds k) (x : Site M)
    (h : ∀ e, op.d (G e) 1 ≤ a) (p : 0 ≤ a) :
    op.d (offsetPath G w x) 1 ≤ 6*k.val*a := by
  have m : ((walks k w).length:ℝ) ≤ 6*k.val :=
    by exact_mod_cast ((YMCS.MeanSeries.walk_length k w).trans (by omega :
        6*(k.val-1) ≤ 6*k.val))
  exact (path_near h _ _).trans (mul_le_mul_of_nonneg_right m p)

end
end YMCS.Torus.Squares
