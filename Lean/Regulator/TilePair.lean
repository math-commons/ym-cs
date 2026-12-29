import TileImaginary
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


/-- Compare two transports with a linearized difference t. The gain is
the product of the common radius a and the actual comparison price z. -/
structure PairBound (c : Axis) (A B : SU) (t a z : ℝ) : Prop where
  left : op.d A 1 ≤ a
  right : op.d B 1 ≤ a
  gap : op.d A B ≤ z
  err : |sinPart A c - sinPart B c - t| ≤ a*z

lemma d_pos (A B : SU) : 0 ≤ op.d A B := norm_nonneg _

lemma near_mul (x : op.d A 1 ≤ a) (y : op.d B 1 ≤ a') : op.d (A*B) 1 ≤ a+a' :=
  (op.triangle _ A _).trans (by
    rw [show op.d (A*B) A = op.d B 1 by simpa using op.left A B 1]
    linarith)

lemma PairBound.same (c : Axis) (p : op.d A 1 ≤ a) : PairBound c A A 0 a 0 :=
  ⟨p,p,(op.zero _).le,by simp⟩

lemma PairBound.exactly (c : Axis) (x : op.d A 1 ≤ a) (y : op.d B 1 ≤ a)
    (d : op.d A B ≤ z) : PairBound c A B (sinPart A c - sinPart B c) a z :=
  ⟨x,y,d,by simpa using mul_nonneg ((d_pos _ _).trans x) ((d_pos _ _).trans d)⟩

lemma PairBound.chain (x : PairBound c A B t a u) (y : PairBound c B C s a v) :
    PairBound c A C (t+s) a (u+v) := by
  refine ⟨x.left,y.right,(op.triangle _ B _).trans (add_le_add x.gap y.gap),?_⟩
  rw [show sinPart A c - sinPart C c - (t+s) =
    (sinPart A c - sinPart B c - t) + (sinPart B c - sinPart C c - s) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add x.err y.err)

lemma PairBound.times (x : PairBound c A B t a u) (y : PairBound c C D s a' v) :
    PairBound c (A*C) (B*D) (t+s) (a+a') (u+v) := by
  refine ⟨near_mul x.left y.left,near_mul x.right y.right,
    (mul_dist _ _ _ _).trans (add_le_add x.gap y.gap),?_⟩
  have g := (imag_product A B C D c).trans
    (add_le_add (mul_le_mul x.gap y.left (d_pos ..) ((d_pos ..).trans x.gap))
      (mul_le_mul x.right y.gap (d_pos ..) ((d_pos ..).trans x.right)))
  have j := abs_le.mp g
  have h := abs_le.mp x.err
  have e := abs_le.mp y.err
  rw [abs_le]
  constructor <;> linarith

lemma PairBound.rev (x : PairBound c A B t a u) : PairBound c A⁻¹ B⁻¹ (-t) a u := by
  have h (A B : SU) : op.d A⁻¹ B⁻¹ = op.d A B := by
    rw [← op.right B,inv_mul_cancel,← op.left A,mul_inv_cancel_left,mul_one]
    exact norm_sub_rev _ _
  refine ⟨by simpa using (h A 1).trans_le x.left,
    by simpa using (h B 1).trans_le x.right,(h A B).trans_le x.gap,?_⟩
  rw [imag_inv,imag_inv,show -sinPart A c - -sinPart B c - -t =
    -(sinPart A c - sinPart B c - t) by ring,abs_neg]
  exact x.err

end
end YMCS.Torus.Squares
