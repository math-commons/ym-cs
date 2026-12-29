import TilePair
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


lemma PairBound.swap (x : PairBound c A B t a u) : PairBound c B A (-t) a u := by
  refine ⟨x.right,x.left,(norm_sub_rev _ _).trans_le x.gap,?_⟩
  rw [show sinPart B c - sinPart A c - -t =
    -(sinPart A c - sinPart B c - t) by ring,abs_neg]
  exact x.err

lemma closing (A B : SU) (c : Axis) :
    |sinPart A c - sinPart B c - sinPart (A*B⁻¹) c| ≤ op.d A B * op.d B 1 := by
  have h := imag_product A B B⁻¹ B⁻¹ c
  have o : sinPart 1 c = 0 := imag_one
  rw [mul_inv_cancel,o,sub_zero,sub_self,sub_zero,op.zero,mul_zero,add_zero,
    Slice.Continuation.inverse_small] at h
  rwa [abs_sub_comm]

lemma path_near (h : ∀ e, op.d (F e) 1 ≤ a) (x : Site M) (p : List Dir) :
    op.d ((Torus.links F).along x p) 1 ≤ p.length*a := by
  induction p generalizing x with
  | nil => simp [Links.along,op.zero]
  | cons e p ih =>
    have b : op.d ((Torus.links F).U x e) 1 ≤ a := by
      simp only [Torus.links]
      split
      · rw [Slice.Continuation.inverse_small]; exact h _
      · exact h _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact near_mul b (ih _)

def leg (F : Field M) (x : Site M) (i : Axis) (n : ℕ) :=
  (Torus.links F).along x (segment i n)

lemma leg_near (h : ∀ e, op.d (F e) 1 ≤ a) (x : Site M) (i : Axis) (n : ℕ) :
    op.d (leg F x i n) 1 ≤ n*a := by
  simpa only [leg,YMCS.TreeQuotient.segment,List.length_replicate] using path_near h x (segment i n)

lemma leg_zero : leg F x i 0 = 1 := rfl

lemma leg_succ : leg F x i (n+1) = F (x,i)*leg F (x + d M i) i n := by
  unfold leg YMCS.TreeQuotient.segment
  rw [List.replicate_succ]
  rfl

lemma leg_one : leg F x i 1 = F (x,i) := by rw [leg_succ,leg_zero,mul_one]

def elbow (F : Field M) (x : Site M) (i : Axis) (n : ℕ) (j : Axis) (m : ℕ) :=
  leg F x i n * leg F (x+n • d M i) j m

lemma elementary (h : ∀ e, op.d (F e) 1 ≤ a)
    (b : op.d (face F x i j) 1 ≤ r) (c : Axis) :
    PairBound c (elbow F x i 1 j 1) (elbow F x j 1 i 1)
      (sinPart (face F x i j) c) ((1+1:ℝ)*a) r := by
  simp only [elbow,leg_one,one_smul,add_mul,one_mul]
  have d₁ := near_mul (h (x,i)) (h (step x i,j))
  have d₂ := near_mul (h (x,j)) (h (step x j,i))
  have u : op.d (F (x,i) * F (step x i,j)) (F (x,j) * F (step x j,i)) ≤ r :=
    (forward_face F x i j).trans_le b
  refine ⟨d₁,d₂,u,?_⟩
  rw [face,mul_assoc _ (F (step x j,i))⁻¹,← _root_.mul_inv_rev,mul_comm (a+a)]
  exact (closing _ _ _).trans
    (mul_le_mul u d₂ (d_pos ..) ((d_pos ..).trans u))

end
end YMCS.Torus.Squares
