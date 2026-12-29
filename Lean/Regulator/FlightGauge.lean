import LayerPass
import WilsonFrames
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))

lemma kernel_cell (V : Field N) (i : Axis) (x y : Site N) (s t : Spin) :
    cell (kernel V i) x y s t = blockHop V i x y s t := by
  ext c d
  simp [cell,kernel,hop,blockHop,channel_entry]

lemma kernel_rotate (g : Frames N) (V : Field N) (i : Axis) :
    kernel (rotate g V) i = framed g (kernel V i) := by
  apply cells
  intro x y s t
  rw [framed,diagonal_right,diagonal_left,Pi.inv_apply,kernel_cell,kernel_cell]
  unfold blockHop
  rw [channel_back,channel_rotated]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma screen_frame (f : Site N → Prop) (g : Frames N) :
    framed g (screen f) = screen f := by
  have c : Commute (screen f) (Torus.diagonal g) := by
    apply screen_commute
    intro a b h
    have e : a.1 = b.1 := by by_contra n; exact h (by simp [Torus.diagonal,n])
    rw [e]
  rw [framed,← c.eq,mul_assoc,diagonal_inverse,mul_one]

lemma frame_plus (g : Frames N) (A B : Kernel N) :
    framed g (A+B) = framed g A + framed g B := by
  rw [framed,mul_add,add_mul,framed,framed]

lemma frame_minus (g : Frames N) (A B : Kernel N) :
    framed g (A-B) = framed g A - framed g B := by
  rw [framed,mul_sub,sub_mul,framed,framed]

lemma frame_scale (g : Frames N) (u : ℝ) (A : Kernel N) :
    framed g (u • A) = u • framed g A := by
  rw [framed,mul_smul_comm,smul_mul_assoc,framed]
end
end YMCS.Torus.WilsonFree.Layers
